import LeanChat.Protocol.Rotation
import LeanChat.OpenPGP.KeyCheck
import LeanChat.Util.Time
import LeanChat.Client.Display

/-!
# Contacts, and how they change (`docs/PLAN.md` §10.4, Stage 42)

A contact is a name and the key pinned for it: under the fingerprint the user checked out of band
(`contact add`, `contact fetch`), or **by rotation**, because the contact's previous key named it as
its successor in a rotation notice (D19). A contact keeps its **former keys**, each with what ended
it, so that a message from one is refused with the reason, and so that a later revocation of a former
key can be applied (D23).

A contact's key is **live** unless it is revoked (a revocation that verifies is stored with the key)
or suspended. `pinned`, what `Concrete.receive` is given, holds only live keys, so a message from a
revoked or rotated-away key fails check 2, whatever time it is signed with (D20).

Changes, all checked here, wherever they come from (a file, or the server):
* `applyRevocation`: a revocation that verifies under a contact's current or former key is stored
  with it. A revocation **for compromise** (or giving no reason) of a key also **suspends** every
  contact whose current key was pinned by rotation from it, directly or through later rotations:
  the rotation may have been made by whoever had the key (D23).
* `applyRotation`: a notice naming a successor, signed by a contact's current, live key, moves the
  contact to the new key (which must pass `checkKey` and not be pinned already); the old key becomes
  a former key, with the notice.
* `applyKeyBlock`: a key block (as gpg exports a revoked key) for a key we have pinned: its
  revocations are applied.

**Update files** (`readUpdate`): a revocation certificate; a rotation notice file (the notice,
armored as a message, then the new key, armored); or a key block carrying revocations.
-/

namespace LeanChat.Client

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-- A key a contact had before its current one. -/
structure FormerKey where
  fingerprint : List UInt8
  /-- The key, with its revocations if any were applied. -/
  key : KeyBlock
  /-- The rotation notice (armored file) that named the next key, if it was rotated away. -/
  notice : Option String := none
  /-- The key it was itself pinned by rotation from (`none`: pinned out of band). -/
  rotatedFrom : Option (List UInt8) := none
  deriving Inhabited

/-- A contact: a name, and a key pinned under its lean-chat fingerprint. -/
structure Contact where
  name : String
  fingerprint : List UInt8
  key : KeyBlock
  /-- The key this one was pinned by rotation from (`none`: pinned out of band). -/
  rotatedFrom : Option (List UInt8) := none
  /-- The contact's former keys, oldest first. -/
  former : List FormerKey := []
  /-- Why the key is suspended, if it is (D23). -/
  suspended : Option String := none
  /-- The name the key was fetched under from the server, to look for updates there. -/
  serverName : Option String := none
  deriving Inhabited

/-- The revocation of a key that verifies, if any. -/
def revocationOf (k : KeyBlock) : Option Signature := k.revocations.head?

/-- The reason of a revocation, for people: its code's name, and the text its maker gave, quoted
    (`Display.quote`: it is the key holder's text, so it stays on one line and in quotes, Stage 46). -/
def revocationReasonLine (sig : Signature) : String :=
  match sig.revocationReason? with
  | some (c, []) => revocationReasonName c
  | some (c, text) => s!"{revocationReasonName c}: {quote ((String.fromUTF8? (Bytes.ofList text)).getD "?")}"
  | none => revocationReasonName 0

def revocationLine (sig : Signature) : String :=
  s!"revoked on {Time.utcDate (sig.creationTime?.getD 0)} ({revocationReasonLine sig})"

/-- Why the contact's key is not used, if it is not: revoked, or suspended. -/
def Contact.refusal (c : Contact) : Option String :=
  match revocationOf c.key with
  | some sig => some s!"{c.name}'s key was {revocationLine sig}"
  | none => c.suspended

def Contact.live (c : Contact) : Bool := c.refusal.isNone

/-- The contacts as `Concrete.receive` takes them: the live keys. -/
def pinned (cs : List Contact) : Contacts :=
  (cs.filter (·.live)).map fun c => (c.fingerprint, c.key)

def senderName (cs : List Contact) (fpr : List UInt8) : String :=
  ((cs.find? (·.fingerprint == fpr)).map (·.name)).getD "?"

/-- The status of a contact, for `contact list`. -/
def Contact.status (c : Contact) : String :=
  match c.refusal with
  | some why => s!"NOT USED: {why}"
  | none => match c.rotatedFrom with
    | some f => s!"pinned by rotation from {hexOf (f.take 8)}…"
    | none => "pinned"

/-- Why a message claiming to be from `fpr` is refused, if `fpr` is a key some contact has or had. -/
def whyRefused (cs : List Contact) (fpr : List UInt8) : Option String := Id.run do
  for c in cs do
    if c.fingerprint == fpr then
      if let some why := c.refusal then return some why
    for f in c.former do
      if f.fingerprint == fpr then
        return some (match revocationOf f.key with
          | some sig => s!"it claims to be from a former key of {c.name}, {revocationLine sig}"
          | none => s!"it claims to be from a former key of {c.name}, which named its successor")
  return none

/-! ## Revocations -/

/-- The keys pinned by rotation since the last key pinned out of band: the current key's
    predecessors, newest first. -/
def Contact.rotationChain (c : Contact) : List (List UInt8) :=
  let rec go (fuel : Nat) (f? : Option (List UInt8)) : List (List UInt8) :=
    match fuel, f? with
    | 0, _ | _, none => []
    | fuel + 1, some f => f :: go fuel ((c.former.find? (·.fingerprint == f)).bind (·.rotatedFrom))
  go (c.former.length + 1) c.rotatedFrom

/-- Record the revocation `sig` wherever it revokes a key a contact has or had. A revocation for
    compromise also suspends the contacts pinned by rotation from that key (D23). The new contacts,
    and what changed, for the user. -/
def applyRevocation (cs : List Contact) (sig : Signature) :
    Except String (List Contact × List String) := do
  let revokes (k : KeyBlock) : Bool := (verifyRevocation k.primary sig).toBool
  let already (k : KeyBlock) : Bool := k.revocations.any (·.serialize == sig.serialize)
  let mut out : Array Contact := #[]
  let mut said : Array String := #[]
  let mut revoked : Array (List UInt8) := #[]
  for c in cs do
    let mut c := c
    if revokes c.key then
      revoked := revoked.push c.fingerprint
      unless already c.key do
        c := { c with key := c.key.addRevocation sig }
        said := said.push s!"{c.name}'s key is {revocationLine sig}: nothing from it is accepted, and nothing is sent to it"
    let mut former : Array FormerKey := #[]
    for f in c.former do
      if revokes f.key then
        revoked := revoked.push f.fingerprint
        if already f.key then former := former.push f
        else
          former := former.push { f with key := f.key.addRevocation sig }
          said := said.push s!"a former key of {c.name} is {revocationLine sig}"
      else former := former.push f
    out := out.push { c with former := former.toList }
  if revoked.isEmpty then throw "the revocation does not revoke a key any of your contacts has or had"
  -- D23: a key revoked for compromise vouches for nothing.
  if sig.revokedForCompromise then
    out := out.map fun c =>
      if c.suspended.isNone && c.rotationChain.any (revoked.contains ·) then
        { c with suspended := some s!"{c.name}'s key was pinned by rotation from a key that was revoked as compromised, so the rotation may not be {c.name}'s; check {c.name}'s fingerprint out of band and pin the key again" }
      else c
    for c in out do
      if let some why := c.suspended then
        if !cs.any (fun c' => c'.name == c.name && c'.suspended.isSome) then said := said.push why
  return (out.toList, said.toList)

/-! ## Rotations -/

/-- What applying a rotation did. -/
inductive RotationResult where
  | applied (contacts : List Contact) (message : String)
  /-- The notice is about a key the contact had before (already applied, or older than the pin). -/
  | stale (name : String)
  /-- The notice is about a key no contact has or had. -/
  | unknown

/-- Move the contact whose current key is the notice's old key to the new key. The notice must be
    signed by that key, which must be live; the new key must pass `checkKey` at `now` and not be pinned
    for another contact. `text` is the notice file, kept with the former key. -/
def applyRotation (cs : List Contact) (notice : SignedMessage) (text : String) (newKey : KeyBlock)
    (now : Nat) : Except String RotationResult := do
  let r ← Rotation.decode notice.literal.data
  match cs.find? (·.fingerprint == r.oldFpr) with
  | none =>
    match cs.find? (fun c => c.former.any (·.fingerprint == r.oldFpr)) with
    | some c => return .stale c.name
    | none => return .unknown
  | some c =>
    if let some why := c.refusal then throw s!"not applied: {why}"
    discard <| verifyRotation c.key newKey notice
    discard <| (checkKey newKey now).mapError (s!"the new key cannot be used: {·}")
    if let some other := cs.find? (·.fingerprint == r.newFpr) then
      throw s!"the new key is already pinned as contact '{other.name}'"
    let fk : FormerKey :=
      { fingerprint := c.fingerprint, key := c.key, notice := some text, rotatedFrom := c.rotatedFrom }
    let c' : Contact :=
      { c with fingerprint := r.newFpr, key := newKey, rotatedFrom := some r.oldFpr,
               former := c.former ++ [fk] }
    return .applied (cs.map fun x => if x.name == c.name then c' else x)
      s!"{c.name} moved to a new key, named by the old one: {hexOf (r.newFpr.take 8)}…"

/-! ## Files -/

/-- What an update file holds. -/
inductive Update where
  | revocation (sig : Signature)
  | rotation (notice : SignedMessage) (text : String) (newKey : KeyBlock)
  | keyBlock (k : KeyBlock)

/-- Read an update file: a rotation notice file, a key block, or a revocation certificate. -/
def readUpdate (raw : ByteArray) : Except String Update := do
  if let some text := String.fromUTF8? raw then
    if (armorBlocks text).length = 2 then
      let (notice, key) ← readNoticeFile text
      return .rotation notice text key
  match readRevocation raw with
  | .ok sig => return .revocation sig
  | .error e =>
    match readKeyBlock raw with
    | .ok k => return .keyBlock k
    | .error _ => throw s!"not a revocation certificate, rotation notice or key: {e}"

/-- The sender a message's envelope names, read without checking anything: only to explain a
    refusal. -/
def claimedSender (me : SecretKeyBlock) (w : List UInt8) : Option (List UInt8) := do
  let s ← (unsealBytes me w).toOption
  let e ← (decodeEnvelope s.literal.data).toOption
  return e.fromFpr

/-- A refusal, with the reason when the message claims to come from a key a contact has given up:
    revoked, rotated away, or suspended (check 2 refuses it as from no contact). -/
def explainRejection (me : SecretKeyBlock) (cs : List Contact) (w : List UInt8) (r : Rejection) :
    String :=
  match r with
  | .unknownSender =>
    match (claimedSender me w).bind (whyRefused cs) with
    | some why => s!"{r}: {why}"
    | none => toString r
  | _ => toString r

/-- Apply the revocations a key block carries, if it is a key some contact has or had. -/
def applyKeyBlock (cs : List Contact) (k : KeyBlock) : Except String (List Contact × List String) := do
  let revs := k.revocations
  if revs.isEmpty then throw "the key carries no revocation"
  revs.foldlM (init := (cs, [])) fun (cs, said) sig => do
    let (cs', s) ← applyRevocation cs sig
    return (cs', said ++ s)

/-- Apply what an update file holds. The new contacts, and what changed. -/
def applyUpdate (cs : List Contact) (u : Update) (now : Nat) :
    Except String (List Contact × List String) :=
  match u with
  | .revocation sig => applyRevocation cs sig
  | .keyBlock k => applyKeyBlock cs k
  | .rotation notice text k => do
    match ← applyRotation cs notice text k now with
    | .applied cs' m => return (cs', [m])
    | .stale name => throw s!"the notice is about a former key of {name}: nothing to do"
    | .unknown => throw "the notice is about a key none of your contacts has pinned"

end LeanChat.Client
