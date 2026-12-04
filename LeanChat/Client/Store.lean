import Lean.Data.Json
import LeanChat.Client.State
import LeanChat.OpenPGP.KeyCheck
import LeanChat.OpenPGP.Dump
import LeanChat.OpenPGP.Armor

/-!
# The profile directory (`docs/PLAN.md` §2.3, Stage 15)

Each profile lives in `<home>/<profile>/`, where `<home>` is `--home`, else `$LEAN_CHAT_HOME`, else
`~/.lean-chat`:

| file            | content                                                                    |
|-----------------|----------------------------------------------------------------------------|
| `secret.asc`    | the profile's secret key, armored; readable only by its owner              |
| `contacts.json` | name → pinned lean-chat fingerprint and public key (armored)               |
| `seen.json`     | the seen-set: sender fingerprint and id of every accepted message          |
| `inbox.jsonl`   | every delivered message, one JSON object per line                          |
| `lock`          | locked exclusively while a command reads and writes the profile            |

**Accepting a message** (`acceptMessage`) holds the lock, loads the state, computes the new state with
the pure `Client.accept`, and writes it: the seen-set first, then the inbox, each to a temporary file
that is flushed and then renamed over the old one. Only then is the message shown. So:
* a crash before the seen-set is renamed leaves the old state: the message was never shown, and can be
  opened again;
* after that, the id is in the seen-set: the message is never accepted again, even if it was not yet
  shown (at most once);
* a file is always either the old or the new version, never partly written.

Loading checks the invariant of `Client.State` (every inbox message is in the seen-set) and refuses an
inconsistent profile, and checks that each contact's key has the fingerprint it is pinned under.

`flush` hands the data to the operating system; Lean exposes no `fsync`, so after a power failure (not
a process crash) a write may be lost. That, rolling a profile back from a backup, and using one key
from two devices are what `Environment.localStateIntegrity` assumes away.

`crash` arguments are for fault-injection tests only: they abort at the named step.
-/

namespace LeanChat.Client

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-! ## Reading keys -/

def packetsOf (raw : ByteArray) : Except String (List Packet) := do
  let data ← Dump.binaryOrArmored raw
  match parsePackets (Bytes.toList data) with
  | .ok infos => pure (infos.map (·.packet))
  | .error e => throw s!"malformed packet stream {e}"

/-- The one transferable public key in `raw` (binary or armored). -/
def readKeyBlock (raw : ByteArray) : Except String KeyBlock := do
  let blocks ← keyBlocks (← packetsOf raw)
  let [b] := blocks | throw s!"expected one key, found {blocks.length}"
  return b

/-- The one transferable secret key in `raw` (binary or armored). -/
def readSecretKeyBlock (raw : ByteArray) : Except String SecretKeyBlock := do
  secretKeyBlock (← packetsOf raw)

def armorKey (b : KeyBlock) : String :=
  Armor.encode { kind := .publicKey, data := Bytes.ofList (serializeAll b.packets) }

def armorSecretKey (b : SecretKeyBlock) : String :=
  Armor.encode { kind := .privateKey, data := Bytes.ofList (serializeAll b.packets) }

/-- A lean-chat fingerprint typed by a user: 64 hex digits, spaces allowed, either case. -/
def parseFingerprint (s : String) : Option (List UInt8) := do
  let b ← Hex.decode (String.ofList (s.toList.filter (!·.isWhitespace)))
  if b.size = 32 then some (Bytes.toList b) else none

def showFingerprint (f : List UInt8) : String := formatFingerprint (Bytes.ofList f)

/-! ## JSON forms -/

def Contact.toJson (c : Contact) : Lean.Json :=
  Lean.Json.mkObj [("name", c.name), ("fingerprint", hexOf c.fingerprint), ("key", armorKey c.key)]

def Contact.fromJson? (j : Lean.Json) : Except String Contact := do
  let name ← j.getObjValAs? String "name"
  let some fpr := parseFingerprint (← j.getObjValAs? String "fingerprint")
    | throw s!"contact {name}: the fingerprint is not 64 hex digits"
  let key ← (readKeyBlock (Bytes.ofString (← j.getObjValAs? String "key"))).mapError (s!"contact {name}: " ++ ·)
  if Concrete.fingerprint key ≠ fpr then
    throw s!"contact {name}: the stored key does not have the fingerprint it is pinned under"
  return { name, fingerprint := fpr, key }

def renderContacts (cs : List Contact) : String :=
  (Lean.Json.mkObj [("version", 1), ("contacts", Lean.Json.arr (cs.map Contact.toJson).toArray)]).pretty ++ "\n"

def parseContacts (text : String) : Except String (List Contact) := do
  let j ← Lean.Json.parse text
  let v ← j.getObjValAs? Nat "version"
  if v ≠ 1 then throw s!"unsupported contacts version {v}"
  let items ← j.getObjValAs? (Array Lean.Json) "contacts"
  items.toList.mapM Contact.fromJson?

def Delivered.toJson (d : Delivered) : Lean.Json :=
  Lean.Json.mkObj [("from", d.sender), ("fromFpr", hexOf d.env.fromFpr), ("toFpr", hexOf d.env.toFpr),
    ("id", hexOf d.env.msgId), ("time", d.env.timestamp), ("text", d.env.text)]

def Delivered.fromJson? (j : Lean.Json) : Except String Delivered := do
  let hexField (name : String) : Except String (List UInt8) := do
    let some b := Hex.decode (← j.getObjValAs? String name) | throw s!"inbox: {name} is not hex"
    pure (Bytes.toList b)
  let fromFpr ← hexField "fromFpr"
  let toFpr ← hexField "toFpr"
  let msgId ← hexField "id"
  let timestamp ← j.getObjValAs? Nat "time"
  let text ← j.getObjValAs? String "text"
  let sender ← j.getObjValAs? String "from"
  return { sender, env := { fromFpr, toFpr, msgId, timestamp, body := Bytes.toList text.toUTF8 } }

def renderInbox (inbox : List Delivered) : String :=
  String.join (inbox.map fun d => d.toJson.compress ++ "\n")

def parseInbox (text : String) : Except String (List Delivered) :=
  ((text.splitOn "\n").filter (· ≠ "")).mapM fun line => (Lean.Json.parse line).bind Delivered.fromJson?

/-! ## The profile directory -/

structure Profile where
  name : String
  dir : System.FilePath

def Profile.secretPath (p : Profile) : System.FilePath := p.dir / "secret.asc"
def Profile.contactsPath (p : Profile) : System.FilePath := p.dir / "contacts.json"
def Profile.seenPath (p : Profile) : System.FilePath := p.dir / "seen.json"
def Profile.inboxPath (p : Profile) : System.FilePath := p.dir / "inbox.jsonl"
def Profile.lockPath (p : Profile) : System.FilePath := p.dir / "lock"

/-- Profile names: letters, digits, `.`, `_`, `-`; not starting with `.`. -/
def profileNameOk (n : String) : Bool :=
  !n.isEmpty && !n.startsWith "." && n.all fun c => c.isAlphanum || c == '.' || c == '_' || c == '-'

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

def Profile.loadContacts (p : Profile) : IO (List Contact) := do
  match ← readTextIfExists p.contactsPath with
  | some text => orThrowAt p.contactsPath (parseContacts text)
  | none => return []

def Profile.saveContacts (p : Profile) (cs : List Contact) : IO Unit :=
  writeAtomic p.contactsPath (renderContacts cs)

/-- Load the seen-set and the inbox; refuse a state in which a delivered message is not in the
    seen-set. -/
def Profile.loadState (p : Profile) : IO State := do
  let seen ← match ← readTextIfExists p.seenPath with
    | some text => orThrowAt p.seenPath (SeenSet.parse text)
    | none => pure {}
  let inbox ← match ← readTextIfExists p.inboxPath with
    | some text => orThrowAt p.inboxPath (parseInbox text)
    | none => pure []
  let st : State := { seen, inbox }
  unless decide st.Inv do
    throw (IO.userError s!"{p.dir}: inconsistent profile: a message in the inbox is not in the seen-set")
  return st

/-- Where a fault-injection test crashes `saveState`. -/
structure Crash where
  seen : Option CrashPoint := none
  inbox : Option CrashPoint := none

/-- Write the seen-set, then the inbox. -/
def Profile.saveState (p : Profile) (st : State) (crash : Crash := {}) : IO Unit := do
  writeAtomic p.seenPath (st.seen.render ++ "\n") crash.seen
  writeAtomic p.inboxPath (renderInbox st.inbox) crash.inbox

/-- Accept a message into the profile: lock, load, `accept`, save. The caller shows a delivered
    message only after this returns. -/
def Profile.acceptMessage (p : Profile) (w : List UInt8) (crash : Crash := {}) : IO Decision :=
  p.withLock do
    let me ← p.loadSecret
    let contacts ← p.loadContacts
    let st ← p.loadState
    let (st', d) := accept me contacts st w
    if d matches .delivered _ then p.saveState st' crash
    return d

end LeanChat.Client
