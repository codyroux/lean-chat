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
  a former key, with the notice. A notice signed by a key the contact moved away from, naming
  another successor than the one pinned, is a **conflict** (Stage 51, D31): a key names one
  successor, so two mean someone else has the key (`Security.two_successors_leaked`), and the contact
  is suspended if its current key was pinned by rotation through that key
  (`applyRotation_conflict`).
* `applyKeyBlock`: a key block (as gpg exports a revoked key) for a key we have pinned: its
  revocations are applied.
* `addContact`, `removeContact`: what `contact add`, `contact fetch` and `contact remove` do.

`Security.Contacts` (Stage 56) proves each of these is a sequence of steps of the model's runs, and
keeps the contacts the run's pins.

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

/-- Names and fingerprints are unique among contacts: what `contact add` (`pinContact`) and
    `applyRotation` check (Stage 56). -/
def ContactsWF (cs : List Contact) : Prop :=
  (cs.map (·.name)).Nodup ∧ (cs.map (·.fingerprint)).Nodup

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

/-- `sig` revokes the key `k`: it verifies as `k`'s revocation. -/
def revokesKey (sig : Signature) (k : KeyBlock) : Bool := (verifyRevocation k.primary sig).toBool

/-- `k` already carries the revocation `sig`. -/
def hasRevocation (sig : Signature) (k : KeyBlock) : Bool := k.revocations.any (·.serialize == sig.serialize)

/-- `sig` recorded with contact `c`: with its current key, if it revokes it (and once recorded it
    reads back, so the key is no longer live), and with each former key it revokes. -/
def revokeContact (sig : Signature) (c : Contact) : Contact :=
  let k' := c.key.addRevocation sig
  { c with
    key := if revokesKey sig c.key && !hasRevocation sig c.key && (revocationOf k').isSome then k' else c.key
    former := c.former.map fun f =>
      if revokesKey sig f.key && !hasRevocation sig f.key then { f with key := f.key.addRevocation sig } else f }

/-- The D23 suspension: a contact whose key was pinned by rotation from a key in `revoked`. -/
def suspendForChain (revoked : List (List UInt8)) (c : Contact) : Contact :=
  if c.suspended.isNone && c.rotationChain.any (revoked.contains ·) then
    { c with suspended := some s!"{c.name}'s key was pinned by rotation from a key that was revoked as compromised, so the rotation may not be {c.name}'s; check {c.name}'s fingerprint out of band and pin the key again" }
  else c

/-- Record the revocation `sig` wherever it revokes a key a contact has or had. A revocation for
    compromise also suspends the contacts pinned by rotation from that key (D23). The new contacts,
    and what changed, for the user. Each contact changes on its own (`revokeContact`, then
    `suspendForChain`), so a revocation only ever stops keys being used (Stage 56,
    `revokeContact_shrinks`). -/
def applyRevocation (cs : List Contact) (sig : Signature) :
    Except String (List Contact × List String) := do
  let revokes := revokesKey sig
  let already := hasRevocation sig
  let revoked : List (List UInt8) := cs.flatMap fun c =>
    (if revokes c.key then [c.fingerprint] else []) ++ (c.former.filter (revokes ·.key)).map (·.fingerprint)
  let said : List String := cs.flatMap fun c =>
    (if revokes c.key && !already c.key then
      [s!"{c.name}'s key is {revocationLine sig}: nothing from it is accepted, and nothing is sent to it"]
     else []) ++
    c.former.filterMap fun f =>
      if revokes f.key && !already f.key then some s!"a former key of {c.name} is {revocationLine sig}" else none
  if revoked.isEmpty then throw "the revocation does not revoke a key any of your contacts has or had"
  let out := cs.map (revokeContact sig)
  -- D23: a key revoked for compromise vouches for nothing.
  if sig.revokedForCompromise then
    let out := out.map (suspendForChain revoked)
    let suspended := out.filterMap fun c =>
      c.suspended.bind fun why => if !cs.any (fun c' => c'.name == c.name && c'.suspended.isSome) then some why else none
    return (out, said ++ suspended)
  return (out, said)
/-! ## Adding and removing -/

/-- `contact add` and `contact fetch`, once the fingerprint is confirmed: `c` is added, unless its
    name or its key is already a contact's. -/
def addContact (cs : List Contact) (c : Contact) : Except String (List Contact) := do
  if cs.any (·.name == c.name) then throw s!"there is already a contact named '{c.name}'"
  if let some other := cs.find? (·.fingerprint == c.fingerprint) then
    throw s!"this key is already pinned as contact '{other.name}'"
  return cs ++ [c]

/-- `contact remove`. -/
def removeContact (cs : List Contact) (name : String) : Except String (List Contact) := do
  unless cs.any (·.name == name) do throw s!"no contact named '{name}'"
  return cs.filter (·.name != name)

/-! ## Rotations -/

/-- The key pinned by rotation from `f`, among the contact's keys, if any. -/
def Contact.successorOf (c : Contact) (f : List UInt8) : Option (List UInt8) :=
  if c.rotatedFrom == some f then some c.fingerprint
  else (c.former.find? (·.rotatedFrom == some f)).map (·.fingerprint)

/-- Why a contact is suspended when its key `f` named a second successor (D31). -/
def conflictReason (name : String) (f : List UInt8) : String :=
  s!"{name}'s former key {hexOf (f.take 8)}… named two different keys as its successor, so someone else has that key and the rotation may not be {name}'s; check {name}'s fingerprint out of band and pin the key again"

/-- Suspend the contacts named `name` (keeping an earlier reason). -/
def suspendNamed (cs : List Contact) (name why : String) : List Contact :=
  cs.map fun x => if x.name == name then { x with suspended := x.suspended.or (some why) } else x

/-- What applying a rotation did. -/
inductive RotationResult where
  | applied (contacts : List Contact) (message : String)
  /-- The notice is about a key the contact had before (already applied, or older than the pin). -/
  | stale (name : String)
  /-- The notice is about a key no contact has or had. -/
  | unknown
  /-- The notice is signed by a key a contact moved away from, and names another successor than the
      one pinned (D31): the contacts, the contact suspended if its key depends on that rotation. -/
  | conflict (contacts : List Contact) (message : String)

/-- What a notice by the contact's former key `f` means: nothing new if it names the successor
    pinned, or does not verify; otherwise a conflict (D31). -/
def formerNotice (cs : List Contact) (c : Contact) (f : FormerKey) (notice : SignedMessage)
    (newKey : KeyBlock) (r : Rotation) : RotationResult :=
  match c.successorOf f.fingerprint with
  | some s =>
    if s != r.newFpr && (verifyRotation f.key newKey notice).toBool then
      if c.rotationChain.contains f.fingerprint then
        .conflict (suspendNamed cs c.name (conflictReason c.name f.fingerprint)) (conflictReason c.name f.fingerprint)
      else
        .conflict cs s!"a former key of {c.name} named two different keys as its successor, so someone else has it; {c.name}'s current key was pinned out of band since, so it is still used"
    else .stale c.name
  | none => .stale c.name

/-- Move the contact whose current key is the notice's old key to the new key. The notice must be
    signed by that key, which must be live; the new key must pass `checkKey` at `now` and not be pinned
    for another contact. `text` is the notice file, kept with the former key. A notice by a key the
    contact moved away from is `formerNotice`. -/
def applyRotation (cs : List Contact) (notice : SignedMessage) (text : String) (newKey : KeyBlock)
    (now : Nat) : Except String RotationResult := do
  let r ← Rotation.decode notice.literal.data
  match cs.find? (·.fingerprint == r.oldFpr) with
  | none =>
    match cs.find? (fun c => c.former.any (·.fingerprint == r.oldFpr)) with
    | some c =>
      match c.former.find? (·.fingerprint == r.oldFpr) with
      | some f => return formerNotice cs c f notice newKey r
      | none => return .stale c.name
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

/-- **A conflicting notice suspends the contact** (Stage 51, D31): a notice that is no contact's
    current key's, verifies under a key contact `c` moved away from, and names another successor than
    the one `c` pinned, is a conflict; when `c`'s key was pinned by rotation through that key, no
    contact named `c.name` is live afterwards. -/
theorem applyRotation_conflict {cs : List Contact} {notice : SignedMessage} {text : String}
    {newKey : KeyBlock} {now : Nat} {r : Rotation} {c : Contact} {f : FormerKey} {s : List UInt8}
    (hd : Rotation.decode notice.literal.data = .ok r)
    (hcur : cs.find? (·.fingerprint == r.oldFpr) = none)
    (hc : cs.find? (fun c => c.former.any (·.fingerprint == r.oldFpr)) = some c)
    (hf : c.former.find? (·.fingerprint == r.oldFpr) = some f)
    (hs : c.successorOf f.fingerprint = some s) (hne : s ≠ r.newFpr)
    (hv : (verifyRotation f.key newKey notice).toBool = true)
    (hch : c.rotationChain.contains f.fingerprint = true) :
    ∃ cs', applyRotation cs notice text newKey now =
        .ok (.conflict cs' (conflictReason c.name f.fingerprint)) ∧
      ∀ c' ∈ cs', c'.name = c.name → c'.live = false := by
  refine ⟨suspendNamed cs c.name (conflictReason c.name f.fingerprint), ?_, ?_⟩
  · have hne' : (s != r.newFpr) = true := bne_iff_ne.mpr hne
    simp only [applyRotation, hd, hcur, hc, hf, formerNotice, hs, hne', hv, hch, Bool.and_self,
      ite_true, bind, Except.bind, pure, Except.pure]
  · intro c' hm hn
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hm
    by_cases hx : (x.name == c.name) = true
    · simp only [hx, ite_true, Contact.live, Contact.refusal]
      split <;> cases x.suspended <;> rfl
    · simp only [hx] at hn
      exact absurd (beq_iff_eq.mpr hn) hx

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
    | .conflict cs' m => return (cs', [m])
    | .unknown => throw "the notice is about a key none of your contacts has pinned"

end LeanChat.Client
