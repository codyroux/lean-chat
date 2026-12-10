import Lean.Data.Json
import LeanChat.Client.State
import LeanChat.OpenPGP.KeyCheck
import LeanChat.OpenPGP.KeyFile

/-!
# The profile directory (`docs/PLAN.md` §2.3, Stage 15)

Each profile lives in `<home>/<profile>/`, where `<home>` is `--home`, else `$LEAN_CHAT_HOME`, else
`~/.lean-chat`:

| file            | content                                                                    |
|-----------------|----------------------------------------------------------------------------|
| `secret.asc`    | the profile's secret key, armored; readable only by its owner              |
| `contacts.json` | name → pinned lean-chat fingerprint and public key (armored)               |
| `inbox.jsonl`   | every delivered message, and every gap skipped, one JSON object per line   |
| `held.jsonl`    | messages that arrived early, waiting for an earlier one (D10)              |
| `sent.json`     | the number of the next message to each contact (D8), and the outbox (D11)  |
| `archive.jsonl` | inbox entries archived (D12): kept for the user, never read for replay      |
| `server.json`   | the server, the name registered there, how far each mailbox has been read  |
| `lock`          | locked exclusively while a command reads and writes the profile            |

**Accepting a message** (`acceptMessage`) holds the lock, loads the state, computes the new state with
the pure `Client.receiveOne`, and writes it: the inbox, then the held messages, each to a temporary
file that is flushed and then renamed over the old one. Only then is anything shown. The number
expected in each stream (a sender and one of our keys, Stage 47) is read from the inbox
(`State.next`), so:
* a crash before the inbox is renamed leaves the old state: the message was never shown, and can be
  opened again;
* after that, the message is in the inbox and its number is used: it is never accepted again, even
  if it was not yet shown (at most once);
* a file is always either the old or the new version, never partly written; held messages that a
  crash left behind after their delivery are dropped when the profile is loaded.

**Sending** composes the message with the next number for the contact and writes the number and the
message (in the outbox) to `sent.json` in one write before it is posted (`queueLocked`); it leaves
the outbox once the server has it (`unqueueLocked`). So a number is never used twice, and a crash
between composing and posting loses nothing (D11). `seal` takes its number alone (`takeSeq`). Receiving never writes `sent.json` and sending
never writes the inbox, so a `chat` session's sender and poller do not overwrite each other.

Loading checks the invariant of `Client.State` (the inbox is in order: from each sender, 0, 1, 2, …)
and refuses an inconsistent profile, and checks that each contact's key has the fingerprint it is
pinned under. A profile from before Stage 31 (an inbox without sequence numbers, and a `seen.json`)
is refused with an explanation. An inbox from before Stage 47 (version 2, counters per sender) is
read into streams (`migrateInbox`), and held messages without their receiving key are given the
key that opens them (`placeHeld`); the next save writes version 3.

`flush` hands the data to the operating system; Lean exposes no `fsync`, so after a power failure (not
a process crash) a write may be lost. That, rolling a profile back from a backup, and using one key
from two devices are what `Environment.localStateIntegrity` assumes away.

`crash` arguments are for fault-injection tests only: they abort at the named step.
-/

namespace LeanChat.Client

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-! ## JSON forms -/

def FormerKey.toJson (f : FormerKey) : Lean.Json :=
  Lean.Json.mkObj ([("fingerprint", Lean.toJson (hexOf f.fingerprint)), ("key", Lean.toJson (armorKey f.key))] ++
    (f.notice.map fun n => [("notice", Lean.toJson n)]).getD [] ++
    (f.rotatedFrom.map fun r => [("rotatedFrom", Lean.toJson (hexOf r))]).getD [])

def Contact.toJson (c : Contact) : Lean.Json :=
  Lean.Json.mkObj ([("name", Lean.toJson c.name), ("fingerprint", Lean.toJson (hexOf c.fingerprint)),
      ("key", Lean.toJson (armorKey c.key))] ++
    (c.rotatedFrom.map fun r => [("rotatedFrom", Lean.toJson (hexOf r))]).getD [] ++
    (if c.former.isEmpty then [] else [("former", Lean.Json.arr (c.former.map FormerKey.toJson).toArray)]) ++
    (c.suspended.map fun w => [("suspended", Lean.toJson w)]).getD [] ++
    (c.serverName.map fun n => [("serverName", Lean.toJson n)]).getD [])

/-- An optional field. -/
def optField {α : Type} [Lean.FromJson α] (j : Lean.Json) (k : String) : Except String (Option α) :=
  match j.getObjVal? k with
  | .ok v => some <$> Lean.fromJson? v
  | .error _ => pure none

def fingerprintField (what s : String) : Except String (List UInt8) :=
  match parseFingerprint s with
  | some f => pure f
  | none => throw s!"{what}: the fingerprint is not 64 hex digits"

/-- A key pinned under `fpr`: it must have that fingerprint. -/
def keyField (what : String) (fpr : List UInt8) (text : String) : Except String KeyBlock := do
  let key ← (readKeyBlock (Bytes.ofString text)).mapError (s!"{what}: " ++ ·)
  if Concrete.fingerprint key ≠ fpr then
    throw s!"{what}: the stored key does not have the fingerprint it is pinned under"
  return key

def FormerKey.fromJson? (name : String) (j : Lean.Json) : Except String FormerKey := do
  let what := s!"contact {name}, former key"
  let fpr ← fingerprintField what (← j.getObjValAs? String "fingerprint")
  let key ← keyField what fpr (← j.getObjValAs? String "key")
  let rotatedFrom ← match ← optField (α := String) j "rotatedFrom" with
    | some r => some <$> fingerprintField what r
    | none => pure none
  return { fingerprint := fpr, key, notice := ← optField j "notice", rotatedFrom }

def Contact.fromJson? (j : Lean.Json) : Except String Contact := do
  let name ← j.getObjValAs? String "name"
  let what := s!"contact {name}"
  let fpr ← fingerprintField what (← j.getObjValAs? String "fingerprint")
  let key ← keyField what fpr (← j.getObjValAs? String "key")
  let rotatedFrom ← match ← optField (α := String) j "rotatedFrom" with
    | some r => some <$> fingerprintField what r
    | none => pure none
  let former ← match j.getObjValAs? (Array Lean.Json) "former" with
    | .ok items => items.toList.mapM (FormerKey.fromJson? name)
    | .error _ => pure []
  return { name, fingerprint := fpr, key, rotatedFrom, former, suspended := ← optField j "suspended",
           serverName := ← optField j "serverName" }

/-- Contacts are written as version 2 (Stage 42: former keys, rotation, suspension, server name);
    version 1 (name, fingerprint, key) is still read. -/
def renderContacts (cs : List Contact) : String :=
  (Lean.Json.mkObj [("version", 2), ("contacts", Lean.Json.arr (cs.map Contact.toJson).toArray)]).pretty ++ "\n"

def parseContacts (text : String) : Except String (List Contact) := do
  let j ← Lean.Json.parse text
  let v ← j.getObjValAs? Nat "version"
  if v ≠ 1 ∧ v ≠ 2 then throw s!"unsupported contacts version {v}"
  let items ← j.getObjValAs? (Array Lean.Json) "contacts"
  items.toList.mapM Contact.fromJson?

def Delivered.toJson (d : Delivered) : Lean.Json :=
  Lean.Json.mkObj [("from", d.sender), ("fromFpr", hexOf d.env.fromFpr), ("toFpr", hexOf d.env.toFpr),
    ("id", hexOf d.env.msgId), ("seq", d.env.seq), ("time", d.env.timestamp), ("text", d.env.text),
    ("receivedAt", d.receivedAt)]

def Delivered.fromJson? (j : Lean.Json) : Except String Delivered := do
  let hexField (name : String) : Except String (List UInt8) := do
    let some b := Hex.decode (← j.getObjValAs? String name) | throw s!"inbox: {name} is not hex"
    pure (Bytes.toList b)
  let fromFpr ← hexField "fromFpr"
  let toFpr ← hexField "toFpr"
  let msgId ← hexField "id"
  let seq ← (j.getObjValAs? Nat "seq").mapError fun _ =>
    "inbox: a message has no sequence number (written by lean-chat before Stage 31)"
  let timestamp ← j.getObjValAs? Nat "time"
  let text ← j.getObjValAs? String "text"
  let sender ← j.getObjValAs? String "from"
  let receivedAt := (j.getObjValAs? Nat "receivedAt").toOption.getD 0
  return { sender, env := { fromFpr, toFpr, msgId, seq, timestamp, body := Bytes.toList text.toUTF8 },
           receivedAt }

/-- A message as `Delivered.toJson`; a skip as
    `{"skip": true, "from", "fromFpr", "toFpr", "first", "upto"}`. -/
def Entry.toJson : Entry → Lean.Json
  | .message d => d.toJson
  | .skip sender f t a j => Lean.Json.mkObj [("skip", true), ("from", sender), ("fromFpr", hexOf f),
      ("toFpr", hexOf t), ("first", a), ("upto", j)]

/-- An entry; a skip written before Stage 47 has no `toFpr`, read as empty (`migrateInbox` fills it). -/
def Entry.fromJson? (j : Lean.Json) : Except String Entry := do
  match j.getObjValAs? Bool "skip" with
  | .ok true =>
    let some f := Hex.decode (← j.getObjValAs? String "fromFpr") | throw "inbox: fromFpr is not hex"
    let t ← match j.getObjValAs? String "toFpr" with
      | .ok s => match Hex.decode s with
        | some t => pure (Bytes.toList t)
        | none => throw "inbox: toFpr is not hex"
      | .error _ => pure []
    return .skip (← j.getObjValAs? String "from") (Bytes.toList f) t (← j.getObjValAs? Nat "first")
      (← j.getObjValAs? Nat "upto")
  | _ => return .message (← Delivered.fromJson? j)

/-- `[[sender fingerprint, our fingerprint, number], ...]`, fingerprints in hex. -/
def Archived.toJson (c : Archived) : Lean.Json :=
  Lean.Json.arr ((c.entries.map fun ((f, t), n) => Lean.Json.arr #[hexOf f, hexOf t, n]).toArray)

def Archived.fromJson? (j : Lean.Json) : Except String Archived := do
  let items ← j.getArr?
  let entries ← items.toList.mapM fun item => do
    let #[f, t, n] ← item.getArr? | throw "an archived counter must be [fingerprint, fingerprint, number]"
    let some fb := Hex.decode (← f.getStr?) | throw "an archived counter's fingerprint is not hex"
    let some tb := Hex.decode (← t.getStr?) | throw "an archived counter's fingerprint is not hex"
    pure ((Bytes.toList fb, Bytes.toList tb), ← n.getNat?)
  return ⟨entries⟩

/-- The version of `inbox.jsonl` written (Stage 47: streams per receiving key, D26). -/
def inboxVersion : Nat := 3

/-- The inbox file: a first line `{"version": 3, "archived": [[from, to, number], ...]}` (D12, D26),
    then one entry per line. -/
def renderInbox (inbox : List Entry) (archived : Archived := {}) : String :=
  (Lean.Json.mkObj [("version", inboxVersion), ("archived", archived.toJson)]).compress ++ "\n" ++
    String.join (inbox.map fun e => e.toJson.compress ++ "\n")

/-- The entries of an inbox file. -/
def renderEntries (entries : List Entry) : String :=
  String.join (entries.map fun e => e.toJson.compress ++ "\n")

/-- An inbox file as read: its entries, and its archived counters, per stream (version 3) or, written
    before Stage 47, per sender only (version 2: no version line, maybe `{"archived": …}`). -/
inductive InboxFile where
  | v3 (entries : List Entry) (archived : Archived)
  | v2 (entries : List Entry) (archived : Counters)

def parseInboxFile (text : String) : Except String InboxFile := do
  let lines := (text.splitOn "\n").filter (· ≠ "")
  let entries (ls : List String) := ls.mapM fun line => (Lean.Json.parse line).bind Entry.fromJson?
  match lines with
  | first :: rest =>
    let j ← Lean.Json.parse first
    match j.getObjValAs? Nat "version" with
    | .ok v =>
      if v ≠ inboxVersion then throw s!"unsupported inbox version {v}"
      return .v3 (← entries rest) (← Archived.fromJson? (← j.getObjVal? "archived"))
    | .error _ =>
      match j.getObjVal? "archived" with
      | .ok a => return .v2 (← entries rest) (← Counters.fromJson? a)
      | .error _ => return .v2 (← entries lines) {}
  | [] => return .v3 [] {}

/-- **Reading an inbox from before Stage 47** (D26). Version 2 counted per sender only, so its skips
    and archived counters do not say which of our keys they were for. Each archived counter goes to
    the stream of the sender's first message in the inbox (else our current key `current`); each
    skip goes to the one stream, among those of the sender's messages and `current`, whose number it
    starts at. A skip that fits no stream, or more than one, is refused. -/
def migrateInbox (current : List UInt8) (entries : List Entry) (archived2 : Counters) :
    Except String (List Entry × Archived) := do
  let messages := entries.filterMap Entry.message?
  let keysOf (f : List UInt8) : List UInt8 :=
    ((messages.find? (·.env.fromFpr == f)).map (·.env.toFpr)).getD current
  let archived : Archived := ⟨archived2.entries.map fun (f, n) => ((f, keysOf f), n)⟩
  let mut acc : Array Entry := #[]
  for e in entries do
    match e with
    | .skip sender f [] a j =>
      let candidates := ((messages.filter (·.env.fromFpr == f)).map (·.env.toFpr) ++ [current]).eraseDups
      match candidates.filter (fun t => nextAfter archived acc.toList (f, t) == a) with
      | [t] => acc := acc.push (.skip sender f t a j)
      | _ => throw s!"inbox (written before Stage 47): the skip of messages {a + 1} to {j} from {sender} cannot be placed in one stream; move inbox.jsonl out of the profile to start a new inbox"
    | e => acc := acc.push e
  return (acc.toList, archived)

def parseInbox (text : String) : Except String (List Entry) :=
  (parseInboxFile text).map fun
    | .v3 es _ => es
    | .v2 es _ => es

def Held.toJson (h : Held) : Lean.Json :=
  Lean.Json.mkObj [("fromFpr", hexOf h.fromFpr), ("toFpr", hexOf h.toFpr), ("seq", h.seq),
    ("message", hexOf h.wire)]

/-- A held message; one written before Stage 47 has no `toFpr`, read as empty (`Profile.loadState`
    finds the key it was sealed to). -/
def Held.fromJson? (j : Lean.Json) : Except String Held := do
  let hexField (name : String) : Except String (List UInt8) := do
    let some b := Hex.decode (← j.getObjValAs? String name) | throw s!"held: {name} is not hex"
    pure (Bytes.toList b)
  let toFpr ← match j.getObjVal? "toFpr" with
    | .ok _ => hexField "toFpr"
    | .error _ => pure []
  return { fromFpr := ← hexField "fromFpr", toFpr, seq := ← j.getObjValAs? Nat "seq",
           wire := ← hexField "message" }

def renderHeld (held : List Held) : String :=
  String.join (held.map fun h => h.toJson.compress ++ "\n")

def parseHeld (text : String) : Except String (List Held) :=
  ((text.splitOn "\n").filter (· ≠ "")).mapM fun line => (Lean.Json.parse line).bind Held.fromJson?

def Outgoing.toJson (o : Outgoing) : Lean.Json :=
  Lean.Json.mkObj [("to", hexOf o.to), ("name", o.name), ("seq", o.seq), ("message", o.message)]

def Outgoing.fromJson? (j : Lean.Json) : Except String Outgoing := do
  let some to := Hex.decode (← j.getObjValAs? String "to") | throw "outbox: to is not hex"
  return { to := Bytes.toList to, name := ← j.getObjValAs? String "name", seq := ← j.getObjValAs? Nat "seq",
           message := ← j.getObjValAs? String "message" }

/-- `{"version": 1, "sent": [[fingerprint, next number], ...], "outbox": [...]}`: the numbers and the
    messages not yet accepted by the server, in one file, so that taking a number and keeping the
    message it went into are one write (D11). -/
def renderSent (c : Counters) (outbox : List Outgoing) : String :=
  (Lean.Json.mkObj [("version", 1), ("sent", c.toJson),
    ("outbox", Lean.Json.arr (outbox.map Outgoing.toJson).toArray)]).pretty ++ "\n"

def parseSent (text : String) : Except String (Counters × List Outgoing) := do
  let j ← Lean.Json.parse text
  let v ← j.getObjValAs? Nat "version"
  if v ≠ 1 then throw s!"unsupported sent-counters version {v}"
  let outbox ← match j.getObjValAs? (Array Lean.Json) "outbox" with
    | .ok items => items.toList.mapM Outgoing.fromJson?
    | .error _ => pure []
  return (← Counters.fromJson? (← j.getObjVal? "sent"), outbox)

/-! ## The profile directory -/

structure Profile where
  name : String
  dir : System.FilePath

def Profile.secretPath (p : Profile) : System.FilePath := p.dir / "secret.asc"
def Profile.contactsPath (p : Profile) : System.FilePath := p.dir / "contacts.json"
/-- Where profiles before Stage 31 kept their seen-set. -/
def Profile.oldSeenPath (p : Profile) : System.FilePath := p.dir / "seen.json"
def Profile.inboxPath (p : Profile) : System.FilePath := p.dir / "inbox.jsonl"
def Profile.heldPath (p : Profile) : System.FilePath := p.dir / "held.jsonl"
def Profile.sentPath (p : Profile) : System.FilePath := p.dir / "sent.json"
def Profile.archivePath (p : Profile) : System.FilePath := p.dir / "archive.jsonl"
def Profile.lockPath (p : Profile) : System.FilePath := p.dir / "lock"
def Profile.serverPath (p : Profile) : System.FilePath := p.dir / "server.json"

/-- `--home`, else `$LEAN_CHAT_HOME`, else `~/.lean-chat`. -/
def homeDir (override : Option String) : IO System.FilePath := do
  if let some h := override then return h
  if let some h ← IO.getEnv "LEAN_CHAT_HOME" then return h
  let user ← match ← IO.getEnv "HOME" with
    | some h => pure h
    | none => match ← IO.getEnv "USERPROFILE" with
      | some h => pure h
      | none => throw (IO.userError "cannot find the home directory: set LEAN_CHAT_HOME or use --home")
  return (user : System.FilePath) / ".lean-chat"

def Profile.resolve (home profile : Option String) : IO Profile := do
  let name := profile.getD "default"
  unless profileNameOk name do
    throw (IO.userError s!"invalid profile name '{name}' (letters, digits, '.', '_', '-')")
  return { name, dir := (← homeDir home) / name }

/-- Create the profile directory, private to its owner where the OS supports it. -/
def Profile.ensureDir (p : Profile) : IO Unit := do
  unless ← p.dir.pathExists do
    IO.FS.createDirAll p.dir
    IO.setAccessRights p.dir { user := { read := true, write := true, execution := true } }

/-- Hold the profile's lock while running `act`; refuse if another process holds it. -/
def Profile.withLock {α : Type} (p : Profile) (act : IO α) : IO α := do
  p.ensureDir
  let h ← IO.FS.Handle.mk p.lockPath .append
  unless ← h.tryLock do
    throw (IO.userError s!"the profile '{p.name}' is in use by another lean-chat process; try again when it has finished")
  try act finally h.unlock

/-! ## Writing files safely -/

/-- The steps of `writeAtomic`, at which a fault-injection test may simulate a crash. -/
inductive CrashPoint where
  | writingTemp
  | beforeRename
  | afterRename
  deriving Repr, DecidableEq, BEq

def simulatedCrash : IO.Error := IO.userError "simulated crash (fault-injection test)"

/-- Replace `path` by `content`: write a temporary file, flush it, rename it over `path`. -/
def writeAtomic (path : System.FilePath) (content : String) (crash : Option CrashPoint := none) : IO Unit := do
  let tmp : System.FilePath := path.toString ++ ".tmp"
  if crash == some .writingTemp then
    IO.FS.writeFile tmp (String.ofList (content.toList.take (content.length / 2)))
    throw simulatedCrash
  IO.FS.withFile tmp .write fun h => do
    h.putStr content
    h.flush
  if crash == some .beforeRename then throw simulatedCrash
  IO.FS.rename tmp path
  if crash == some .afterRename then throw simulatedCrash

/-- Write a new file readable only by its owner; never overwrite. -/
def writeSecretFile (path : System.FilePath) (content : String) : IO Unit := do
  if ← path.pathExists then throw (IO.userError s!"{path} already exists; not overwriting it")
  IO.FS.writeFile path ""
  IO.setAccessRights path { user := { read := true, write := true } }
  IO.FS.writeFile path content

/-- Replace a file readable only by its owner: a new one is written beside it (owner-only from the
    start) and renamed over it, so the file is always the old or the new version (Stage 42: `rotate`
    and `revoke` change the profile's key). -/
def replaceSecretFile (path : System.FilePath) (content : String) : IO Unit := do
  let tmp : System.FilePath := path.toString ++ ".new"
  if ← tmp.pathExists then IO.FS.removeFile tmp
  writeSecretFile tmp content
  IO.FS.rename tmp path

/-! ## Loading and saving -/

def readTextIfExists (path : System.FilePath) : IO (Option String) := do
  if ← path.pathExists then return some (← IO.FS.readFile path) else return none

def orThrowAt {α : Type} (path : System.FilePath) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{path}: {e}")

def Profile.hasSecret (p : Profile) : IO Bool := p.secretPath.pathExists

def Profile.loadSecret (p : Profile) : IO SecretKeyBlock := do
  unless ← p.hasSecret do
    throw (IO.userError s!"profile '{p.name}' has no key yet: run `lean-chat keygen` (or `keygen --import`) first")
  orThrowAt p.secretPath (readSecretKeyBlock (← IO.FS.readBinFile p.secretPath))

def Profile.saveSecret (p : Profile) (b : SecretKeyBlock) : IO Unit := do
  p.ensureDir
  writeSecretFile p.secretPath (armorSecretKey b)

/-- Replace the profile's key (`rotate`, `revoke`). -/
def Profile.replaceSecret (p : Profile) (b : SecretKeyBlock) : IO Unit :=
  replaceSecretFile p.secretPath (armorSecretKey b)

/-- The revocation certificate `keygen` writes ahead, as gpg does (Stage 42), for a lost key. -/
def Profile.revocationPath (p : Profile) : System.FilePath := p.dir / "revocation.asc"

/-- Where the profile keeps the secret keys it rotated away from, to read messages still in flight
    to them. -/
def Profile.formerDir (p : Profile) : System.FilePath := p.dir / "former"

/-- Keep a secret key the profile rotated away from. -/
def Profile.saveFormerSecret (p : Profile) (b : SecretKeyBlock) : IO Unit := do
  IO.FS.createDirAll p.formerDir
  writeSecretFile (p.formerDir / s!"{hexOf (Concrete.fingerprint b.pub)}.sec.asc") (armorSecretKey b)

/-- The secret keys the profile rotated away from. -/
def Profile.loadFormerSecrets (p : Profile) : IO (List SecretKeyBlock) := do
  unless ← p.formerDir.pathExists do return []
  let files := (← p.formerDir.readDir).toList.filter (·.fileName.endsWith ".sec.asc")
  files.mapM fun e => do orThrowAt e.path (readSecretKeyBlock (← IO.FS.readBinFile e.path))

/-! ## Former keys' expiry and unpublished notices (Stage 51, D31) -/

def Profile.formerSecretPath (p : Profile) (fpr : List UInt8) : System.FilePath :=
  p.formerDir / s!"{hexOf fpr}.sec.asc"

/-- When a former key was rotated away, to which key, and whether it is kept past its expiry. -/
structure FormerInfo where
  rotated : Nat
  keep : Bool := false
  /-- The key it named (absent for a key rotated away before Stage 51). -/
  successor : Option (List UInt8) := none

def Profile.formerInfoPath (p : Profile) (fpr : List UInt8) : System.FilePath :=
  p.formerDir / s!"{hexOf fpr}.json"

def Profile.saveFormerInfo (p : Profile) (fpr : List UInt8) (i : FormerInfo) : IO Unit :=
  writeAtomic (p.formerInfoPath fpr)
    ((Lean.Json.mkObj ([("rotated", Lean.toJson i.rotated), ("keep", Lean.toJson i.keep)] ++
      (i.successor.map fun s => [("successor", Lean.toJson (hexOf s))]).getD [])).compress ++ "\n")

/-- What is recorded of a former key; for one kept before Stage 51, its file's time. -/
def Profile.loadFormerInfo (p : Profile) (fpr : List UInt8) : IO FormerInfo := do
  match ← readTextIfExists (p.formerInfoPath fpr) with
  | some text => orThrowAt (p.formerInfoPath fpr) do
    let j ← Lean.Json.parse text
    return { rotated := ← j.getObjValAs? Nat "rotated", keep := (j.getObjValAs? Bool "keep").toOption.getD false,
             successor := (j.getObjValAs? String "successor").toOption.bind parseFingerprint }
  | none => return { rotated := (← (p.formerSecretPath fpr).metadata).modified.sec.toNat }

/-- The rotation notices `rotate` made that the server has not acknowledged, oldest first. -/
def Profile.pendingRotationsPath (p : Profile) : System.FilePath := p.dir / "rotation-pending.json"

def Profile.loadPendingRotations (p : Profile) : IO (List String) := do
  match ← readTextIfExists p.pendingRotationsPath with
  | some text => orThrowAt p.pendingRotationsPath do
    let a ← Lean.fromJson? (α := Array String) (← Lean.Json.parse text)
    return a.toList
  | none => return []

def Profile.savePendingRotations (p : Profile) (notices : List String) : IO Unit := do
  if notices.isEmpty then
    if ← p.pendingRotationsPath.pathExists then IO.FS.removeFile p.pendingRotationsPath
  else writeAtomic p.pendingRotationsPath ((Lean.toJson notices.toArray).compress ++ "\n")

/-- Whether a former key rotated away as `i` says has expired at `now`: `maxAge` after the rotation,
    unless kept (D31). Messages sealed to it before the rotation are stale by then. -/
def FormerInfo.expired (i : FormerInfo) (now : Nat) : Bool := !i.keep && i.rotated + Protocol.maxAge ≤ now

/-- Delete the former keys that have expired at `now` (D31), unless a rotation notice is still
    unpublished (contacts who use the server have not moved yet). What was deleted, for the user. -/
def Profile.expireFormer (p : Profile) (now : Nat) : IO (List String) := do
  unless (← p.loadPendingRotations).isEmpty do return []
  let mut said : List String := []
  for k in ← p.loadFormerSecrets do
    let f := fingerprint k.pub
    let i ← p.loadFormerInfo f
    if i.expired now then
      IO.FS.removeFile (p.formerSecretPath f)
      if ← (p.formerInfoPath f).pathExists then IO.FS.removeFile (p.formerInfoPath f)
      said := said ++ [s!"deleted the former key {hexOf (f.take 8)}… of this profile, rotated away on {Time.utcDate i.rotated}: after 30 days, a stolen copy of it could still move contacts who have not moved, and messages sealed to it before the rotation are stale (lean-chat rotate --keep-former keeps a former key)"]
  return said

def Profile.loadContacts (p : Profile) : IO (List Contact) := do
  match ← readTextIfExists p.contactsPath with
  | some text => orThrowAt p.contactsPath (parseContacts text)
  | none => return []

def Profile.saveContacts (p : Profile) (cs : List Contact) : IO Unit :=
  writeAtomic p.contactsPath (renderContacts cs)

/-- The profile's keys, current first, then the former ones (Stage 42). -/
def Profile.loadKeys (p : Profile) : IO (List SecretKeyBlock) := do
  if ← p.hasSecret then return (← p.loadSecret) :: (← p.loadFormerSecrets)
  else return []

/-- A held message written before Stage 47 (no `toFpr`): the key of ours it was sealed to is the
    first of `keys` that authenticates it, else the first key (it is then reported rejected when it
    is retried, D27). -/
def placeHeld (keys : List SecretKeyBlock) (contacts : List Contact) (h : Held) : Held :=
  if h.toFpr ≠ [] then h
  else
    let k := (keys.find? fun k => (authenticate k (pinned contacts) h.wire).toBool).orElse fun _ => keys.head?
    { h with toFpr := (k.map (fingerprint ·.pub)).getD [] }

/-- Load the inbox, the held messages and the sent counters; refuse an inbox that is not in order
    (`State.Inv`), and a profile from before Stage 31. An inbox or held messages from before Stage 47
    are read into streams (`migrateInbox`, `placeHeld`). Held messages already delivered are
    dropped. -/
def Profile.loadState (p : Profile) : IO State := do
  if ← p.oldSeenPath.pathExists then
    throw (IO.userError s!"{p.dir} was written by lean-chat before messages were numbered (Stage 31): move seen.json and inbox.jsonl out of the profile to start a new inbox")
  let file ← match ← readTextIfExists p.inboxPath with
    | some text => orThrowAt p.inboxPath (parseInboxFile text)
    | none => pure (.v3 [] {})
  let held ← match ← readTextIfExists p.heldPath with
    | some text => orThrowAt p.heldPath (parseHeld text)
    | none => pure []
  let old := (file matches .v2 ..) || held.any (·.toFpr == [])
  let keys ← if old then p.loadKeys else pure []
  let current := (keys.head?.map (fingerprint ·.pub)).getD []
  let (inbox, archived) ← match file with
    | .v3 es a => pure (es, a)
    | .v2 es a => orThrowAt p.inboxPath (migrateInbox current es a)
  let held ← if held.any (·.toFpr == []) then do
      let contacts ← p.loadContacts
      pure (held.map (placeHeld keys contacts))
    else pure held
  let (sent, outbox) ← match ← readTextIfExists p.sentPath with
    | some text => orThrowAt p.sentPath (parseSent text)
    | none => pure ({}, [])
  let st : State := { inbox, held, sent, outbox, archived }
  unless decide st.Inv do
    throw (IO.userError s!"{p.dir}: inconsistent profile: the inbox is not in order")
  return st.dropStale

/-- Where a fault-injection test crashes `saveReceived`. -/
structure Crash where
  inbox : Option CrashPoint := none
  held : Option CrashPoint := none

/-- When the inbox passes this many entries, it is archived down to `archiveDownTo` (D12). -/
def archiveAbove : Nat := 2000
def archiveDownTo : Nat := 1000

/-- Archive the first `n` inbox entries: append them to `archive.jsonl` (flushed), and return the
    state without them. The caller writes the state; a crash in between leaves them in both files,
    which is harmless: `archive.jsonl` is never read for replay. -/
def Profile.archiveEntries (p : Profile) (st : State) (n : Nat) : IO State := do
  if n = 0 then return st
  let (st', old) := st.archive n
  IO.FS.withFile p.archivePath .append fun h => do
    h.putStr (renderEntries old)
    h.flush
  return st'

/-- Write what receiving changes: the inbox, then the held messages. An inbox over `archiveAbove`
    entries is archived down to `archiveDownTo` first. The state written. -/
def Profile.saveReceived (p : Profile) (st : State) (crash : Crash := {}) : IO State := do
  let st ← if st.inbox.length > archiveAbove then p.archiveEntries st (st.inbox.length - archiveDownTo)
    else pure st
  writeAtomic p.inboxPath (renderInbox st.inbox st.archived) crash.inbox
  writeAtomic p.heldPath (renderHeld st.held) crash.held
  return st

/-- Receive a message into the profile, the caller holding the lock: load, `receiveOne`, save. What
    happened to the message, and the held messages delivered after it. The caller shows them only
    after this returns. -/
def Profile.receiveLocked (p : Profile) (me : SecretKeyBlock) (contacts : List Contact) (w : List UInt8)
    (crash : Crash := {}) : IO (Decision × List Released) := do
  let st ← p.loadState
  let (st', d, released) := receiveOne me contacts (← KeyGen.now) st w
  if st' != st then discard <| p.saveReceived st' crash
  return (d, released)

/-- Archive the inbox, the caller holding the lock: keep the newest `keep` entries, or (with
    `before`) archive the oldest entries signed before that time. How many entries were archived. -/
def Profile.archiveLocked (p : Profile) (keep : Option Nat) (before : Option Nat) : IO Nat := do
  let st ← p.loadState
  let n := match before with
    | some cutoff => st.olderThan cutoff
    | none => st.inbox.length - keep.getD 100
  let st' ← p.archiveEntries st n
  discard <| p.saveReceived st'
  return n

/-- `receiveLocked`, holding the profile lock. -/
def Profile.acceptMessage (p : Profile) (w : List UInt8) (crash : Crash := {}) :
    IO (Decision × List Released) :=
  p.withLock do
    p.receiveLocked (← p.loadSecret) (← p.loadContacts) w crash

/-- Write what sending changes: the counters and the outbox, in one file. -/
def Profile.saveSent (p : Profile) (st : State) : IO Unit :=
  writeAtomic p.sentPath (renderSent st.sent st.outbox)

/-- The number for the next message to `to`, saved as used before it is returned (D11). For `seal`,
    whose message leaves as a file. The caller holds the lock. -/
def Profile.takeSeqLocked (p : Profile) (to : List UInt8) : IO Nat := do
  let st ← p.loadState
  p.saveSent (st.recordSent to)
  return st.nextSent to

/-- `takeSeqLocked`, holding the profile lock. -/
def Profile.takeSeq (p : Profile) (to : List UInt8) : IO Nat :=
  p.withLock (p.takeSeqLocked to)

/-- Compose a message to `c` with the next number for it, and save the number as used together with
    the message, in the outbox (D11), before it is posted. The caller holds the lock. -/
def Profile.queueLocked (p : Profile) (me : SecretKeyBlock) (c : Contact) (body : List UInt8) :
    IO Outgoing := do
  let st ← p.loadState
  match st.prepareSend me c (← freshId) (← KeyGen.now) (← EncryptionRandomness.generate) body with
  | .ok (st', o, _) =>
    p.saveSent st'
    return o
  | .error e => throw (IO.userError s!"cannot seal the message: {e}")

/-- Take a message out of the outbox, once the server has it. The caller holds the lock. -/
def Profile.unqueueLocked (p : Profile) (o : Outgoing) : IO Unit := do
  let st ← p.loadState
  p.saveSent { st with outbox := st.outbox.filter (· != o) }

/-- For each of our `keys`, accept the gap before the lowest message held from `f` for it, and
    release what follows (`Client.skip`), the caller holding the lock: for each stream with a gap, the
    gap `[first, upto)` and what happened to the messages retried after it. Empty if no message from
    `f` is held beyond the number expected. -/
def Profile.skipLocked (p : Profile) (keys : List SecretKeyBlock) (contacts : List Contact) (f : List UInt8) :
    IO (List ((Nat × Nat) × List Released)) := do
  let mut st ← p.loadState
  let now ← KeyGen.now
  let mut out := #[]
  for k in keys do
    if let some (st', gap, released) := skip k contacts now st f then
      st := st'
      out := out.push (gap, released)
  unless out.isEmpty do discard <| p.saveReceived st
  return out.toList

/-- Streams with held messages, by sender name: the number expected (counting from 1) and how many
    are held; a stream to a key of ours other than `current` (a former one) says so. -/
def heldReport (contacts : List Contact) (current : List UInt8) (st : State) : List String :=
  st.heldSummary.map fun (f, t, next, n) =>
    s!"{n} message(s) from {senderName contacts f} held: message {next + 1} has not arrived" ++
      (if t == current then "" else " (they were sent to a former key of yours)")

end LeanChat.Client
