import LeanChat.Protocol.Rotation

/-!
# Mailbox access signatures (`docs/PLAN.md` D30, Stage 49, red-team F4)

Reading a mailbox, or deleting what has been read from it, takes a signature by the mailbox's own
key over a one-time challenge the server issued. The signed data is the **access statement**

```
"LCa2" ‖ nonce (16 bytes) ‖ mailbox (32 bytes, its lean-chat fingerprint) ‖ action (1 byte) ‖ upto (8 bytes)
       ‖ audience (32 bytes: SHA-256 of the server's canonical URL)
```

where the action is 1 (read; `upto` is 0) or 2 (delete the messages with id ≤ `upto`). The
**audience** names the server the client meant (Stage 55, D39, red-team round 2 S3): the URL it
connects to, in canonical form (`Net.Url.canonical`). A server accepts only its own URLs, so a
signature one server obtained cannot be used at another. A statement from before Stage 55
(`"LCa1"`, no audience) is refused, asking to upgrade. The signature is
a binary document signature carrying the **access tag** `access@lean-chat=v1` in its hashed area, and
neither the chat tag nor the rotation tag. So an access signature is never a chat message (check 3)
nor a rotation notice, and a chat message or notice is never an access signature: four contexts
(chat, rotation, access, everything else) kept apart by their tags. For the security model, an
access signature is a signature made outside chat (`Exec.outside`): it carries neither lean-chat tag
(`signAccess_no_tags`), as `signatureDomain` requires.

Posting to a mailbox stays anonymous: the server learns who reads a mailbox (its owner), not who
writes to it.

Proved:
* `signAccess_no_tags`: an access signature carries neither the chat tag nor the rotation tag;
* `checkAccessTag_ok`: what passes the access check is binary, carries the access tag, and neither
  of the others;
* `Access.decode_encode`: the statement's encoding is read back exactly.
-/

namespace LeanChat.Protocol

open LeanChat.OpenPGP

/-- `"LCa2"` (Stage 55: the statement names its server). -/
def accessMagic : List UInt8 := [0x4C, 0x43, 0x61, 0x32]

/-- `"LCa1"`: the statement of Stages 49–54, which named no server. Only recognized, to refuse it
    with a useful error. -/
def accessMagicV1 : List UInt8 := [0x4C, 0x43, 0x61, 0x31]

/-- The audience naming the server at `canonicalUrl` (`Net.Url.canonical`): its SHA-256. -/
def audienceOf (canonicalUrl : String) : List UInt8 :=
  (Crypto.Hash.sha256 canonicalUrl.toUTF8).toList

/-- What an access signature allows. -/
inductive AccessAction where
  | read
  /-- Delete the messages with id at most `upto`. -/
  | delete (upto : Nat)
  deriving Repr, DecidableEq, Inhabited

def AccessAction.code : AccessAction → UInt8
  | .read => 1
  | .delete _ => 2

def AccessAction.upto : AccessAction → Nat
  | .read => 0
  | .delete u => u

/-- An access statement: the owner of `mailbox` allows `action`, once, by the challenge `nonce`, at
    the server `audience` names (`audienceOf`). -/
structure Access where
  nonce : List UInt8
  mailbox : List UInt8
  action : AccessAction
  audience : List UInt8
  deriving Repr, DecidableEq, Inhabited

def Access.Valid (a : Access) : Prop :=
  a.nonce.length = 16 ∧ a.mailbox.length = 32 ∧ a.action.upto < 2 ^ 64 ∧ a.audience.length = 32

def Access.encode (a : Access) : List UInt8 :=
  accessMagic ++ a.nonce ++ a.mailbox ++ [a.action.code] ++ BigEndian.encodeList 8 a.action.upto ++
    a.audience

def accessV1Error : String :=
  "an access statement from before lean-chat Stage 55, which names no server: upgrade lean-chat"

/-- Read an access statement strictly: the length, the magic, and a known action. -/
def Access.decode (d : List UInt8) : Except String Access :=
  if d.length = 61 ∧ d.take 4 = accessMagicV1 then .error accessV1Error
  else if d.length ≠ 93 then .error "not an access statement (wrong length)"
  else if d.take 4 ≠ accessMagic then .error "not an access statement (wrong magic)"
  else
    let nonce := (d.drop 4).take 16
    let mailbox := (d.drop 20).take 32
    let upto := BigEndian.decodeList ((d.drop 53).take 8)
    let audience := d.drop 61
    match (d[52]? : Option UInt8) with
    | some 1 => if upto = 0 then .ok ⟨nonce, mailbox, .read, audience⟩ else .error "a read names no upto"
    | some 2 => .ok ⟨nonce, mailbox, .delete upto, audience⟩
    | _ => .error "not an access statement (unknown action)"

/-! ## Signing and checking -/

/-- The hashed subpackets of an access signature: issuer fingerprint, creation time, access tag. -/
def accessSubpackets (key : PublicKey) (created : Nat) : List RawSubpacket :=
  [Subpacket.issuerFingerprint (Bytes.toList key.fingerprint), Subpacket.creationTime created,
   accessTag.subpacket]

/-- Sign the access statement `a` with the Ed25519 seed of `key`, at time `created`. -/
def signAccess (seed : Crypto.Ed25519.Seed) (key : PublicKey) (created : Nat) (a : Access) :
    Option SignedMessage := do
  let sig ← sign seed 0x00 8 (accessSubpackets key created) (issuerHints key) a.encode
  return { onePass := ⟨0x00, 8, Bytes.toList key.keyId, true⟩,
           literal := ⟨0x62, [], created, a.encode⟩, sig }

/-- The access signature for `a` by the primary key of `k`. -/
def accessBy (k : SecretKeyBlock) (created : Nat) (a : Access) : Except String SignedMessage :=
  match k.pub.primary.material,
      (BytesN.ofBytes? (Bytes.ofList k.primarySecret) : Option Crypto.Ed25519.Seed) with
  | .ed25519 _, some seed =>
    match signAccess seed k.pub.primary created a with
    | some m => .ok m
    | none => .error "signing failed: a primitive returned a result of the wrong size"
  | .ed25519 _, none => .error "malformed Ed25519 secret"
  | .cv25519 .., _ => .error "an encryption key cannot make signatures"

/-- The access tag must be in the hashed area of a binary signature, and neither of the other
    lean-chat tags may be. -/
def checkAccessTag (sig : Signature) : Except String Unit :=
  if sig.sigType ≠ 0x00 then .error (notBinaryError sig)
  else if !sig.hasAccessTag then .error "the signature does not carry the lean-chat access tag (access@lean-chat=v1)"
  else if sig.hasChatTag || sig.hasRotationTag then .error "the signature carries another lean-chat tag too"
  else .ok ()

/-- Verify an access signature by the mailbox key `key`: its statement. -/
def verifyAccess (key : KeyBlock) (m : SignedMessage) : Except String Access := do
  verifyMessage key.primary m
  checkAccessTag m.sig
  Access.decode m.literal.data

/-! ## Proofs -/

theorem accessTag_decode : Notation.decode? accessTag.encode = some accessTag := by decide

theorem accessTag_ne_chatTag : (accessTag == chatTag) = false := by decide

theorem accessTag_ne_rotationTag : (accessTag == rotationTag) = false := by decide

theorem chatTag_ne_accessTag : (chatTag == accessTag) = false := by decide

theorem rotationTag_ne_accessTag : (rotationTag == accessTag) = false := by decide

theorem accessTag_beq : (accessTag == accessTag) = true := by decide

/-- **An access signature is neither a chat message nor a rotation notice**: it carries neither tag. -/
theorem signAccess_no_tags {seed : Crypto.Ed25519.Seed} {key : PublicKey} {created : Nat} {a : Access}
    {m : SignedMessage} (hs : signAccess seed key created a = some m) :
    m.sig.hasChatTag = false ∧ m.sig.hasRotationTag = false ∧ m.sig.hasAccessTag = true := by
  unfold signAccess at hs
  cases hsig : sign seed 0x00 8 (accessSubpackets key created) (issuerHints key) a.encode with
  | none => simp [hsig] at hs
  | some sig =>
    simp only [hsig, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
    subst hs
    obtain ⟨-, -, hhd, -⟩ := sign_fields hsig
    simp [Signature.hasChatTag, Signature.hasRotationTag, Signature.hasAccessTag, hhd, accessSubpackets,
      notations, Subpacket.issuerFingerprint, Subpacket.creationTime, Notation.subpacket,
      Subpacket.issuerFingerprintType, Subpacket.creationTimeType, Subpacket.notationType, accessTag_decode,
      chatTag_ne_accessTag, rotationTag_ne_accessTag, accessTag_beq]

/-- What passes the access check is binary, carries the access tag, and neither of the others: so it
    fails check 3 and the rotation check. -/
theorem checkAccessTag_ok {sig : Signature} (h : checkAccessTag sig = .ok ()) :
    sig.sigType = 0x00 ∧ sig.hasAccessTag = true ∧ sig.hasChatTag = false ∧ sig.hasRotationTag = false := by
  unfold checkAccessTag at h
  split at h
  · cases h
  · rename_i hb
    split at h
    · cases h
    · rename_i ha
      split at h
      · cases h
      · rename_i ho
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at ho
        simp only [Bool.not_eq_true', Bool.not_eq_false] at ha
        exact ⟨Classical.not_not.mp hb, by simpa using ha, ho.1, ho.2⟩

theorem Access.decode_encode (a : Access) (h : a.Valid) : Access.decode a.encode = .ok a := by
  obtain ⟨hn, hm, hu, ha⟩ := h
  have hl8 := BigEndian.length_encodeList 8 a.action.upto
  have hlen : a.encode.length = 93 := by simp [Access.encode, accessMagic, hn, hm, hl8, ha]
  have htake : a.encode.take 4 = accessMagic := by simp [Access.encode, accessMagic]
  have hd4 : (a.encode.drop 4).take 16 = a.nonce := by simp [Access.encode, accessMagic, hn]
  have hd20 : (a.encode.drop 20).take 32 = a.mailbox := by
    have : a.encode.drop 20 =
        a.mailbox ++ [a.action.code] ++ BigEndian.encodeList 8 a.action.upto ++ a.audience := by
      simp [Access.encode, accessMagic, List.drop_left' hn]
    rw [this]; simp [hm]
  have hd53 : a.encode.drop 53 = BigEndian.encodeList 8 a.action.upto ++ a.audience := by
    have : a.encode = (accessMagic ++ a.nonce ++ a.mailbox ++ [a.action.code]) ++
        (BigEndian.encodeList 8 a.action.upto ++ a.audience) := by simp [Access.encode]
    rw [this, List.drop_left' (by simp [accessMagic, hn, hm])]
  have hd61 : a.encode.drop 61 = a.audience := by
    have : a.encode = (accessMagic ++ a.nonce ++ a.mailbox ++ [a.action.code] ++
        BigEndian.encodeList 8 a.action.upto) ++ a.audience := rfl
    rw [this, List.drop_left' (by simp [accessMagic, hn, hm, hl8])]
  have h52 : (a.encode[52]? : Option UInt8) = some a.action.code := by
    simp [Access.encode, accessMagic, List.getElem?_append_right, hn, hm]
  have hdec : BigEndian.decodeList ((BigEndian.encodeList 8 a.action.upto ++ a.audience).take 8) =
      a.action.upto := by
    rw [List.take_left' hl8]
    exact BigEndian.decodeList_encodeList 8 _ hu
  unfold Access.decode
  simp only [hlen, htake, ne_eq, not_true_eq_false, ↓reduceIte, h52, hd4, hd20, hd53, hd61, hdec]
  cases a with
  | mk nonce mailbox action audience => cases action <;> simp [AccessAction.code, AccessAction.upto]

end LeanChat.Protocol
