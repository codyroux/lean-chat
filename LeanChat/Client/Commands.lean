import LeanChat.Client.Store
import LeanChat.Client.Keygen
import LeanChat.Client.Display
import LeanChat.Client.Out

/-!
# The offline client commands (Stage 15)

Every command works on one profile (`Client.Store`), chosen with `--profile NAME` (or `-p`; default
`default`) under `--home DIR` (default `$LEAN_CHAT_HOME`, else `~/.lean-chat`).

```
lean-chat keygen USERID                      a new key for the profile
lean-chat keygen --import SECRET.asc         use an existing key (e.g. gpg --export-secret-keys)
lean-chat whoami                             the profile's key and lean-chat fingerprint
lean-chat export-key [-o FILE]               the public key, to give to contacts
lean-chat contact add NAME KEY.asc --fingerprint FPR
lean-chat contact list | contact remove NAME
lean-chat contact import FILE                a revocation or rotation notice for a contact
lean-chat seal NAME [TEXT...] [-o FILE]      a message to a contact (TEXT, or standard input)
lean-chat open FILE                          decrypt, check (checks 1–6) and show a message
```

`contact add` pins a key under the lean-chat fingerprint the user compared out of band; without
`--fingerprint` it shows the key's fingerprint and pins nothing. The key must pass `checkKey` (good
self-signatures, not expired), as must the recipient's key and our own when sealing.

`keygen` also writes a revocation certificate ahead (`revocation.asc` in the profile), as gpg does,
to revoke the key if it is ever lost. `contact import` applies a revocation certificate, a rotation
notice file or a key carrying revocations to the contacts (`Client.Contacts`, Stage 42): a revoked or
rotated-away key is no longer used, and messages from it are refused with the reason.

`open` shows a message only after it is recorded in the inbox; opening it again reports a replay. A
message that arrives before an earlier one from its sender is held, and shown after it.
Commands that change the profile hold its lock. Exit codes: 0 success, 1 failure or rejected message,
2 usage error.
-/

namespace LeanChat.Client.Commands

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-- Options shared by the client commands. -/
structure Opts where
  home : Option String := none
  profile : Option String := none
  output : Option String := none
  fingerprint : Option String := none
  importFile : Option String := none
  server : Option String := none
  /-- The pin(s) of an `https://` server's key (`sha256//BASE64`). -/
  serverPin : Option String := none
  /-- A file of CA certificates for an `https://` server. -/
  serverCa : Option String := none
  /-- `chat`: seconds between two fetches of the mailbox. -/
  interval : Option String := none
  /-- `archive`: how many inbox entries to keep. -/
  keep : Option String := none
  /-- `archive`: keep the messages of the last this many days. -/
  days : Option String := none
  /-- `revoke`: the reason (compromised, superseded, retired, none). -/
  reason : Option String := none
  /-- `revoke`: a description of the reason. -/
  text : Option String := none
  /-- `revoke`: publish this certificate instead of making one. -/
  certificate : Option String := none
  /-- `rotate`: publish the notices the server has not acknowledged, instead of rotating. -/
  republish : Bool := false
  /-- `rotate`: keep the key rotated away from past 30 days. -/
  keepFormer : Bool := false
  positional : List String := []

/-- Parse options; `-` alone is a positional argument (standard input). -/
def parseOpts : List String → Except String Opts
  | [] => .ok {}
  | a :: rest =>
    let withValue (set : Opts → String → Opts) : Except String Opts :=
      match rest with
      | v :: rest' =>
        if v.startsWith "--" then .error s!"{a} needs a value"
        else do return set (← parseOpts rest') v
      | [] => .error s!"{a} needs a value"
    match a with
    | "--home" => withValue fun o v => { o with home := some v }
    | "--profile" | "-p" => withValue fun o v => { o with profile := some v }
    | "-o" | "--output" => withValue fun o v => { o with output := some v }
    | "--fingerprint" => withValue fun o v => { o with fingerprint := some v }
    | "--import" => withValue fun o v => { o with importFile := some v }
    | "--server" => withValue fun o v => { o with server := some v }
    | "--server-pin" => withValue fun o v => { o with serverPin := some v }
    | "--server-ca" => withValue fun o v => { o with serverCa := some v }
    | "--interval" => withValue fun o v => { o with interval := some v }
    | "--keep" => withValue fun o v => { o with keep := some v }
    | "--days" => withValue fun o v => { o with days := some v }
    | "--reason" => withValue fun o v => { o with reason := some v }
    | "--text" => withValue fun o v => { o with text := some v }
    | "--certificate" => withValue fun o v => { o with certificate := some v }
    | "--republish" => do return { (← parseOpts rest) with republish := true }
    | "--keep-former" => do return { (← parseOpts rest) with keepFormer := true }
    | _ =>
      if a.startsWith "-" && a != "-" then .error s!"unknown option {a}"
      else do
        let o ← parseOpts rest
        return { o with positional := a :: o.positional }

/-- Run a command: usage errors exit 2, failures 1 (with the message on stderr). -/
def command (name usage : String) (args : List String) (body : Opts → Profile → IO UInt32) : IO UInt32 := do
  match parseOpts args with
  | .error e =>
    Out.warn s!"lean-chat {name}: {e}"
    Out.usage usage
    return 2
  | .ok o =>
    try
      body o (← Profile.resolve o.home o.profile)
    catch e =>
      Out.warn s!"lean-chat {name}: {e}"
      return 1

def usageError (usage : String) : IO UInt32 := do
  Out.usage usage
  return 2

/-- Read all of standard input. -/
partial def readStdin : IO ByteArray := do
  let stdin ← IO.getStdin
  let rec loop (acc : ByteArray) : IO ByteArray := do
    let chunk ← stdin.read 65536
    if chunk.isEmpty then return acc else loop (acc ++ chunk)
  loop .empty

def orFail {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def writeOut (output : Option String) (text : String) : IO Unit :=
  match output with
  | some f => IO.FS.writeFile f text
  | none => Out.document text

/-- A user ID, for people: quoted (`Display.quote`), since whoever made the key chose it. -/
def userIdText (u : List UInt8) : String := quote ((String.fromUTF8? (Bytes.ofList u)).getD "?")

/-! ## Keys -/

def keygenUsage : String :=
  "usage: lean-chat keygen USERID [--profile NAME]          a new key for the profile\n" ++
  "       lean-chat keygen --import SECRET.asc [--profile NAME]  use an existing secret key\n" ++
  "       lean-chat keygen USERID PREFIX                     write PREFIX.pub.asc and PREFIX.sec.asc only"

/-- Check that a secret key can be used for chat now: the public part passes `checkKey`, and we
    hold the secret of its encryption subkey. -/
def checkOwnKey (b : SecretKeyBlock) : IO Unit := do
  let sub ← orFail "this key cannot be used" (checkKey b.pub (← KeyGen.now))
  unless b.decryptionKeys.any (·.pub == sub) do
    throw (IO.userError "this key cannot be used: the secret of its encryption subkey is missing")

/-- Write a revocation certificate ahead (`revocation.asc`), as gpg does: to revoke the key if it is
    lost. Whoever has it can revoke the key, so it is kept like the secret key. -/
def writeRevocationAhead (p : Profile) (b : SecretKeyBlock) : IO Unit := do
  let sig ← orFail "cannot make the revocation certificate"
    (b.revoke (← KeyGen.now) RevocationReason.noReason [])
  replaceSecretFile p.revocationPath (armorRevocation sig)
  Out.say s!"a revocation certificate for this key is in {p.revocationPath}: keep a copy somewhere safe"
  Out.say "  (guard it like the key: whoever publishes it locks your name on the server, until its operator rebinds it, and your contacts suspend the keys they pinned by rotation from this one)"

def printIdentity (p : Profile) (b : SecretKeyBlock) : IO Unit := do
  Out.say s!"profile: {p.name} ({p.dir})"
  for (u, _) in b.pub.userIds do Out.say s!"user ID: {userIdText u}"
  Out.say "lean-chat fingerprint (contacts compare this out of band):"
  Out.sayFingerprint (Bytes.toList b.pub.primary.chatFingerprint)
  Out.say s!"OpenPGP fingerprint: {formatFingerprint b.pub.primary.fingerprint}"

def keygen (args : List String) : IO UInt32 :=
  command "keygen" keygenUsage args fun o p => do
    match o.importFile, o.positional with
    | some file, [] =>
      let b ← orFail file (readSecretKeyBlock (← IO.FS.readBinFile file))
      checkOwnKey b
      p.withLock do
        p.saveSecret b
        Out.say s!"imported the key into profile '{p.name}'"
        writeRevocationAhead p b
        printIdentity p b
      return 0
    | none, [userId] =>
      p.withLock do
        if ← p.hasSecret then throw (IO.userError s!"profile '{p.name}' already has a key ({p.secretPath})")
        let b ← KeyGen.generateIO (Bytes.toList (Bytes.ofString userId))
        p.saveSecret b
        Out.say s!"new key for profile '{p.name}' (secret key in {p.secretPath}, unprotected: keep it private)"
        writeRevocationAhead p b
        printIdentity p b
      return 0
    | none, [_, _] => Keygen.run o.positional
    | _, _ => usageError keygenUsage

def whoami (args : List String) : IO UInt32 :=
  command "whoami" "usage: lean-chat whoami [--profile NAME]" args fun o p => do
    unless o.positional.isEmpty do return ← usageError "usage: lean-chat whoami [--profile NAME]"
    let b ← p.loadSecret
    printIdentity p b
    match checkKey b.pub (← KeyGen.now) with
    | .ok _ => Out.say "status: usable"
    | .error e => Out.say s!"status: NOT usable: {e}"
    return 0

def exportKey (args : List String) : IO UInt32 :=
  let usage := "usage: lean-chat export-key [-o FILE] [--profile NAME]"
  command "export-key" usage args fun o p => do
    unless o.positional.isEmpty do return ← usageError usage
    writeOut o.output (armorKey (← p.loadSecret).pub)
    return 0

/-! ## Contacts -/

def contactUsage : String :=
  "usage: lean-chat contact add NAME KEY.asc --fingerprint FINGERPRINT\n" ++
  "       lean-chat contact fetch NAME [--fingerprint FINGERPRINT] [--server URL]\n" ++
  "       lean-chat contact list\n" ++
  "       lean-chat contact remove NAME\n" ++
  "       lean-chat contact import FILE   (a revocation certificate, rotation notice, or revoked key)"

def checkContactName (name : String) : IO Unit :=
  unless profileNameOk name do
    throw (IO.userError s!"invalid contact name '{name}' (letters, digits, '.', '_', '-')")

/-- Check the fingerprint the user typed (`--fingerprint`) against the key's; `source` says where the
    key came from. -/
def checkTypedFingerprint (typed : String) (fpr : List UInt8) (source : String) : IO Unit := do
  let some expected := parseFingerprint typed
    | throw (IO.userError "--fingerprint must be a lean-chat fingerprint: 64 hex digits (spaces allowed)")
  if expected ≠ fpr then
    throw (IO.userError s!"{source} does not have the fingerprint you gave: it has {showFingerprint fpr}. Do not add it; check how you got the key.")

/-- Pin `key` as the contact `name`, once its fingerprint has been confirmed; `serverName` is the
    name it was fetched under, if it was. -/
def pinContact (p : Profile) (name : String) (key : KeyBlock) (serverName : Option String := none) :
    IO Unit := do
  let fpr := fingerprint key
  p.withLock do
    let cs ← p.loadContacts
    if cs.any (·.name == name) then throw (IO.userError s!"there is already a contact named '{name}'")
    if let some c := cs.find? (·.fingerprint == fpr) then
      throw (IO.userError s!"this key is already pinned as contact '{c.name}'")
    p.saveContacts (cs ++ [{ name, fingerprint := fpr, key, serverName }])
  Out.say s!"added contact '{name}' ({showFingerprint fpr})"

def contact (args : List String) : IO UInt32 :=
  command "contact" contactUsage args fun o p => do
    match o.positional with
    | ["add", name, file] =>
      checkContactName name
      let key ← orFail file (readKeyBlock (← IO.FS.readBinFile file))
      discard <| orFail s!"{file}: this key cannot be used" (checkKey key (← KeyGen.now))
      let fpr := fingerprint key
      let some typed := o.fingerprint
        | Out.warn s!"The key in {file} has the lean-chat fingerprint"
          Out.warnFingerprint fpr
          Out.warn s!"Compare it with {name} over a channel you trust (in person, by phone), then run:"
          Out.warn s!"lean-chat contact add {name} {file} --fingerprint '{showFingerprint fpr}'"
          return 1
      checkTypedFingerprint typed fpr s!"the key in {file}"
      pinContact p name key
      return 0
    | ["list"] =>
      for c in ← p.loadContacts do
        let uid := (c.key.userIds.head?.map (userIdText ·.1)).getD ""
        let status := if c.status == "pinned" then "" else s!"  ({c.status})"
        Out.say s!"{c.name}  {showFingerprint c.fingerprint}  {uid}{status}"
      return 0
    | ["import", file] =>
      let u ← orFail file (readUpdate (← IO.FS.readBinFile file))
      let said ← p.withLock do
        let (cs, said) ← orFail file (applyUpdate (← p.loadContacts) u (← KeyGen.now))
        p.saveContacts cs
        pure said
      Out.sayAll said
      return 0
    | ["remove", name] =>
      p.withLock do
        let cs ← p.loadContacts
        unless cs.any (·.name == name) do throw (IO.userError s!"no contact named '{name}'")
        p.saveContacts (cs.filter (·.name != name))
      Out.say s!"removed contact '{name}'"
      return 0
    | _ => usageError contactUsage

/-! ## Messages -/

def sealUsage : String := "usage: lean-chat seal NAME [TEXT...] [-o FILE]   (the text is read from stdin if not given)"

/-- Text from standard input without the line ending `echo` adds (LF or CRLF). -/
def dropFinalNewline (l : List UInt8) : List UInt8 :=
  match l.reverse with
  | 10 :: 13 :: rest => rest.reverse
  | 10 :: rest => rest.reverse
  | _ => l

def findContact (p : Profile) (name : String) : IO Contact := do
  let some c := (← p.loadContacts).find? (·.name == name)
    | throw (IO.userError s!"no contact named '{name}' (see `lean-chat contact list`)")
  return c

/-- Check both keys (they may have expired). -/
def checkKeys (me : SecretKeyBlock) (c : Contact) : IO Unit := do
  if let some why := c.refusal then throw (IO.userError why)
  checkOwnKey me
  discard <| orFail s!"the key of '{c.name}' cannot be used" (checkKey c.key (← KeyGen.now))

/-- Sign and encrypt `body` to the contact `c`, with sequence number `seq`, armored. -/
def sealTo (me : SecretKeyBlock) (c : Contact) (seq : Nat) (body : List UInt8) : IO String := do
  let wire ← orFail "cannot seal the message" (← composeIO me c.key seq body)
  return Armor.encode { kind := .message, data := Bytes.ofList wire }

/-- Sign and encrypt a message to the contact `name`: the words, or standard input if there are none.
    Both keys are checked first; the message's number is then taken from the profile and saved as
    used (`takeSeq`). The contact, and the message armored. -/
def sealFor (p : Profile) (name : String) (words : List String) : IO (Contact × String) := do
  let me ← p.loadSecret
  let c ← findContact p name
  let body ← if words.isEmpty then pure (dropFinalNewline (Bytes.toList (← readStdin)))
    else pure (Bytes.toList (Bytes.ofString (" ".intercalate words)))
  checkKeys me c
  let seq ← p.takeSeq c.fingerprint
  return (c, ← sealTo me c seq body)

def «seal» (args : List String) : IO UInt32 :=
  command "seal" sealUsage args fun o p => do
    match o.positional with
    | name :: words =>
      let (_, armored) ← sealFor p name words
      writeOut o.output armored
      if let some f := o.output then Out.warn s!"sealed a message to '{name}' in {f}"
      return 0
    | [] => usageError sealUsage

def openUsage : String := "usage: lean-chat open FILE   (FILE may be - for stdin)"

/-- Show a delivered message: a heading, then the text, indented and made safe to print
    (`Out.deliveredLines`), so the text cannot pass for another heading or control the terminal. -/
def showDelivered (d : Delivered) : IO Unit := Out.message d

/-- Show what happened to the held messages retried in their turn (D27): those delivered as
    messages, those rejected as warnings with the reason. -/
def showReleased (p : Profile) (released : List Released) : IO Unit := do
  for x in released do
    match x with
    | .delivered _ d => showDelivered d
    | .rejected h r =>
      let contacts ← p.loadContacts
      let why := explainRejection (← p.loadSecret) contacts h.wire r
      Out.warn s!"held message {h.seq + 1} from {senderName contacts h.fromFpr} rejected when its turn came (not shown): {why}"

def «open» (args : List String) : IO UInt32 :=
  command "open" openUsage args fun o p => do
    match o.positional with
    | [file] =>
      let raw ← if file == "-" then readStdin else IO.FS.readBinFile file
      let data ← orFail file (Dump.binaryOrArmored raw)
      let (dec, released) ← p.acceptMessage (Bytes.toList data)
      let code ← match dec with
        | .delivered d =>
          showDelivered d
          pure 0
        | .held sender expected got =>
          Out.warn s!"lean-chat open: message {got + 1} from {sender} held: message {expected + 1} has not arrived yet; it will be shown after it"
          pure 0
        | .rejected r =>
          let why := explainRejection (← p.loadSecret) (← p.loadContacts) (Bytes.toList data) r
          Out.warn s!"lean-chat open: message rejected: {why}"
          pure 1
      showReleased p released
      return code
    | _ => usageError openUsage

/-! ## `skip` -/

def skipUsage : String :=
  "usage: lean-chat skip NAME   (show NAME's held messages, accepting that the earlier ones never arrived)"

/-- How a skip is reported (numbers shown counting from 1). -/
def skipLine (name : String) (first upto : Nat) : String :=
  if upto = first + 1 then s!"skipped message {first + 1} from {name}: it never arrived"
  else s!"skipped messages {first + 1} to {upto} from {name}: they never arrived"

def «skip» (args : List String) : IO UInt32 :=
  command "skip" skipUsage args fun o p => do
    let [name] := o.positional | usageError skipUsage
    let c ← findContact p name
    let r ← p.withLock do
      p.skipLocked (← p.loadKeys) (← p.loadContacts) c.fingerprint
    if r.isEmpty then
      Out.warn s!"lean-chat skip: nothing from {name} is held, so there is no gap to skip"
      return 1
    for ((first, upto), released) in r do
      Out.say (skipLine name first upto)
      showReleased p released
    return 0

/-! ## `archive` -/

def archiveUsage : String :=
  "usage: lean-chat archive [--keep N | --days D]   (move older inbox entries to archive.jsonl;\n" ++
  "       by default keep the newest 100; the inbox is also archived when it passes 2000 entries)"

def «archive» (args : List String) : IO UInt32 :=
  command "archive" archiveUsage args fun o p => do
    unless o.positional.isEmpty do return ← usageError archiveUsage
    if o.keep.isSome && o.days.isSome then return ← usageError archiveUsage
    let keep ← match o.keep with
      | some k => match k.toNat? with
        | some n => pure (some n)
        | none => throw (IO.userError "--keep must be a whole number")
      | none => pure none
    let before ← match o.days with
      | some d => match d.toNat? with
        | some n => pure (some ((← KeyGen.now) - n * 86400))
        | none => throw (IO.userError "--days must be a whole number")
      | none => pure none
    let n ← p.withLock (p.archiveLocked keep before)
    Out.say s!"archived {n} inbox entr{if n == 1 then "y" else "ies"} to {p.archivePath}"
    return 0

end LeanChat.Client.Commands
