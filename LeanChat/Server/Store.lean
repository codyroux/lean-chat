import LeanChat.Server.Api

/-!
# The server's log (`--data DIR`)

The server keeps its state in memory and records every change, an `Event`, in `DIR/log.jsonl`: one
JSON object per line, appended and flushed before the change is applied and answered. On start the
log is read and replayed (`State.applyAll`), so a restart keeps users and mailboxes (`route_log`:
the state is always the replay of the log).

```
{"event":"user","name":"alice","fingerprint":"<64 hex>","publicKey":"-----BEGIN PGP PUBLIC KEY BLOCK-----…"}
{"event":"message","mailbox":"<64 hex>","id":7,"message":"-----BEGIN PGP MESSAGE-----…"}
{"event":"rotation","name":"alice","notice":"…","fingerprint":"<64 hex>","publicKey":"…"}
{"event":"revocation","fingerprint":"<64 hex>","revocation":"-----BEGIN PGP PUBLIC KEY BLOCK-----…"}
{"event":"rebind","name":"alice","fingerprint":"<64 hex>","publicKey":"…"}
{"event":"deleted","mailbox":"<64 hex>","nonce":"<32 hex>","upto":7}
{"event":"ids","mailbox":"<64 hex>","next":8}
```

Challenges and reads (Stage 49) are not written (`Event.durable`): a restart closes the open
challenges, and clients ask for new ones. Deletes are written. Compaction writes, for each mailbox,
its next id before its messages (`ids`), so ids never repeat across restarts, even for a mailbox
that was emptied.

* **A torn last line** (the server stopped while writing it) is dropped: that change was never
  answered. Any other line that cannot be read stops the server, with its line number.
* **Compaction.** After replaying, the log is rewritten with only what the state holds (the events
  about users and keys, in order, and the messages the mailboxes still keep, oldest first), to a temporary file that is then renamed over
  the log. Dropped messages therefore stop taking disk space at the next start.
* Like the client's files, the log is safe against the process stopping, not against power loss
  (Lean exposes no `fsync`).

The log is the server's own; it is not a security boundary (the server is untrusted). The checks here
keep a damaged file from being half-read.
-/

namespace LeanChat.Server

open LeanChat.OpenPGP LeanChat.Protocol.Concrete

def Event.toJson : Event → Lean.Json
  | .registered u _ => Lean.Json.mkObj [("event", "user"), ("name", u.name),
      ("fingerprint", hexOf u.fingerprint), ("publicKey", u.publicKey)]
  | .stored box m => Lean.Json.mkObj [("event", "message"), ("mailbox", box), ("id", m.id),
      ("message", m.message)]
  | .rotated name notice u => Lean.Json.mkObj [("event", "rotation"), ("name", name), ("notice", notice),
      ("fingerprint", hexOf u.fingerprint), ("publicKey", u.publicKey)]
  | .revoked fpr revocation => Lean.Json.mkObj [("event", "revocation"), ("fingerprint", fpr),
      ("revocation", revocation)]
  | .rebound u => Lean.Json.mkObj [("event", "rebind"), ("name", u.name),
      ("fingerprint", hexOf u.fingerprint), ("publicKey", u.publicKey)]
  | .challenged box nonce now expires => Lean.Json.mkObj [("event", "challenge"), ("mailbox", box),
      ("nonce", nonce), ("now", now), ("expires", expires)]
  | .read nonce => Lean.Json.mkObj [("event", "read"), ("nonce", nonce)]
  | .deleted box nonce upto => Lean.Json.mkObj [("event", "deleted"), ("mailbox", box), ("nonce", nonce),
      ("upto", upto)]
  | .idsFrom box next => Lean.Json.mkObj [("event", "ids"), ("mailbox", box), ("next", next)]

def Event.fromJson? (j : Lean.Json) : Except String Event := do
  match ← j.getObjValAs? String "event" with
  | "user" =>
    let name ← j.getObjValAs? String "name"
    let some fpr := parseFingerprint (← j.getObjValAs? String "fingerprint")
      | throw "the fingerprint is not 64 hex digits"
    return .registered { name, fingerprint := fpr, publicKey := ← j.getObjValAs? String "publicKey" } none
  | "message" =>
    let some box := mailboxKey (← j.getObjValAs? String "mailbox")
      | throw "the mailbox is not a fingerprint (64 hex digits)"
    return .stored box { id := ← j.getObjValAs? Nat "id", message := ← j.getObjValAs? String "message" }
  | "rotation" =>
    let name ← j.getObjValAs? String "name"
    let some fpr := parseFingerprint (← j.getObjValAs? String "fingerprint")
      | throw "the fingerprint is not 64 hex digits"
    return .rotated name (← j.getObjValAs? String "notice")
      { name, fingerprint := fpr, publicKey := ← j.getObjValAs? String "publicKey" }
  | "rebind" =>
    let name ← j.getObjValAs? String "name"
    let some fpr := parseFingerprint (← j.getObjValAs? String "fingerprint")
      | throw "the fingerprint is not 64 hex digits"
    return .rebound { name, fingerprint := fpr, publicKey := ← j.getObjValAs? String "publicKey" }
  | "revocation" =>
    let some f := mailboxKey (← j.getObjValAs? String "fingerprint")
      | throw "the fingerprint is not 64 hex digits"
    return .revoked f (← j.getObjValAs? String "revocation")
  | "deleted" =>
    let some box := mailboxKey (← j.getObjValAs? String "mailbox")
      | throw "the mailbox is not a fingerprint (64 hex digits)"
    return .deleted box (← j.getObjValAs? String "nonce") (← j.getObjValAs? Nat "upto")
  | "ids" =>
    let some box := mailboxKey (← j.getObjValAs? String "mailbox")
      | throw "the mailbox is not a fingerprint (64 hex digits)"
    return .idsFrom box (← j.getObjValAs? Nat "next")
  | e => throw s!"unknown event '{e}'"

def Event.render (e : Event) : String := e.toJson.compress ++ "\n"

/-- The events of a log, and whether its last line was torn (no final newline) and dropped. -/
def parseLog (text : String) : Except String (List Event × Bool) := do
  let lines := text.splitOn "\n"
  -- After the last newline: empty, or a torn line.
  let torn := !(lines.getLastD "").isEmpty
  let complete := lines.dropLast
  let mut events := #[]
  for (line, i) in complete.zipIdx 1 do
    if line.trimAscii.isEmpty then continue
    match (Lean.Json.parse line).mapError (s!"not JSON: {·}") >>= Event.fromJson? with
    | .ok e => events := events.push e
    | .error err => throw s!"line {i}: {err}"
  return (events.toList, torn)

/-- The events that rebuild `st`: the events about users and keys, in order, then each mailbox's
    next id, then every message kept, oldest first within its mailbox. Open challenges are not kept. -/
def State.compacted (st : State) : List Event :=
  let ids := (st.nextIds.toList.mergeSort (fun a b => a.1 ≤ b.1)).map fun (box, n) => Event.idsFrom box n
  let msgs := (st.mailboxes.toList.mergeSort (fun a b => a.1 ≤ b.1)).flatMap fun (box, ms) =>
    ms.toList.map (Event.stored box ·)
  st.keyEvents.toList ++ ids ++ msgs

def State.messageCount (st : State) : Nat := st.mailboxes.fold (fun n _ ms => n + ms.size) 0

/-- The log file of a data directory, open for appending. -/
structure Log where
  path : System.FilePath
  handle : IO.FS.Handle

def logPath (dir : System.FilePath) : System.FilePath := dir / "log.jsonl"

/-- Append an event and flush it. -/
def Log.append (l : Log) (e : Event) : IO Unit := do
  l.handle.putStr e.render
  l.handle.flush

/-- What loading a data directory found. -/
structure Loaded where
  state : State
  log : Log
  /-- A torn last line was dropped. -/
  tornDropped : Bool

/-- Read the log of `dir` (created if missing), replay it from an empty state with `limits`, rewrite it
    compacted, and open it for appending. -/
def loadData (dir : System.FilePath) (limits : Limits) : IO Loaded := do
  IO.FS.createDirAll dir
  let path := logPath dir
  let text ← if ← path.pathExists then IO.FS.readFile path else pure ""
  let (events, torn) ← match parseLog text with
    | .ok r => pure r
    | .error e => throw (IO.userError s!"{path}: {e}")
  let st := ({ limits } : State).applyAll events
  let tmp : System.FilePath := path.toString ++ ".tmp"
  IO.FS.withFile tmp .write fun h => do
    for e in st.compacted do h.putStr e.render
    h.flush
  IO.FS.rename tmp path
  return { state := st, log := { path, handle := ← IO.FS.Handle.mk path .append }, tornDropped := torn }

end LeanChat.Server
