import LeanChat.Protocol.Concrete
import LeanChat.OpenPGP.KeyFile

/-!
# Rotation notices (`docs/PLAN.md` §10.4, D19, Stage 41)

A user who retires a key names its successor in a **rotation notice**: a signed message, made by the
old key, whose literal data is

```
"LCr1" ‖ old fingerprint (32 bytes) ‖ new fingerprint (32 bytes)
```

(lean-chat fingerprints, D7), and whose signature carries the **rotation tag**
`rotation@lean-chat=v1` in its hashed area. The new key travels with the notice; a contact who has
the old key pinned checks the notice with it, and the new key against the fingerprint it names.

The tag is a third signing context. A notice has no chat tag, so it is never accepted as a chat
message (check 3); a chat message has no rotation tag, so it is never accepted as a notice; and a
signature made outside lean-chat carries neither (`signatureDomain`, extended in Stage 45).

Proved:
* `Rotation.decode_encode`, `Rotation.encode_injective`: the notice's data is a strict, injective
  encoding.
* `verifyRotation_signRotation`: a notice made by a key verifies under it, naming the keys it was
  made for (primitive contracts).
* `signRotation_not_chat`, `signMessage_not_rotation`: a notice fails check 3, and a chat message
  fails `checkRotationTag`.
-/

namespace LeanChat.Protocol

open LeanChat.OpenPGP

/-- `"LCr1"`. -/
def rotationMagic : List UInt8 := [0x4C, 0x43, 0x72, 0x31]

/-- What a rotation notice says: the key with fingerprint `oldFpr` is succeeded by `newFpr`. -/
structure Rotation where
  oldFpr : List UInt8
  newFpr : List UInt8
  deriving Repr, DecidableEq, Inhabited

def Rotation.encode (r : Rotation) : List UInt8 := rotationMagic ++ r.oldFpr ++ r.newFpr

def Rotation.Valid (r : Rotation) : Prop := r.oldFpr.length = 32 ∧ r.newFpr.length = 32

/-- Decode a notice's data: all of it, strictly. -/
def Rotation.decode (input : List UInt8) : Except String Rotation :=
  if input.length = 68 ∧ input.take 4 = rotationMagic then
    .ok ⟨(input.drop 4).take 32, input.drop 36⟩
  else .error "not a lean-chat rotation notice of version 1"

theorem Rotation.decode_encode (r : Rotation) (hv : r.Valid) : Rotation.decode r.encode = .ok r := by
  obtain ⟨ho, hn⟩ := hv
  have hm : rotationMagic.length = 4 := rfl
  have hlen : (rotationMagic ++ r.oldFpr ++ r.newFpr).length = 68 := by simp [hm, ho, hn]
  have htake : (rotationMagic ++ r.oldFpr ++ r.newFpr).take 4 = rotationMagic := by
    rw [List.append_assoc, List.take_left' hm]
  have hd4 : (rotationMagic ++ r.oldFpr ++ r.newFpr).drop 4 = r.oldFpr ++ r.newFpr := by
    rw [List.append_assoc, List.drop_left' hm]
  have hd36 : (rotationMagic ++ r.oldFpr ++ r.newFpr).drop 36 = r.newFpr :=
    List.drop_left' (by simp [hm, ho])
  simp only [Rotation.decode, Rotation.encode, hlen, htake, and_self, ↓reduceIte, hd4, hd36,
    List.take_left' ho]

theorem Rotation.encode_injective {r₁ r₂ : Rotation} (h₁ : r₁.Valid) (h₂ : r₂.Valid)
    (he : r₁.encode = r₂.encode) : r₁ = r₂ := by
  have d := Rotation.decode_encode r₁ h₁
  rw [he, Rotation.decode_encode r₂ h₂] at d
  exact (Except.ok.inj d).symm

/-! ## Signing and verifying -/

/-- The hashed subpackets of a notice's signature: issuer fingerprint, creation time, rotation tag. -/
def rotationSubpackets (key : PublicKey) (created : Nat) : List RawSubpacket :=
  [Subpacket.issuerFingerprint (Bytes.toList key.fingerprint), Subpacket.creationTime created,
   rotationTag.subpacket]

/-- Sign the notice `r` with the Ed25519 seed of `key` (the old key), at time `created`. -/
def signRotation (seed : Crypto.Ed25519.Seed) (key : PublicKey) (created : Nat) (r : Rotation) :
    Option SignedMessage := do
  let sig ← sign seed 0x00 8 (rotationSubpackets key created) (issuerHints key) r.encode
  return { onePass := ⟨0x00, 8, Bytes.toList key.keyId, true⟩,
           literal := ⟨0x62, [], created, r.encode⟩, sig }

/-- The notice that the key of `old` is succeeded by `new`, signed by `old` at `created`. -/
def _root_.LeanChat.OpenPGP.SecretKeyBlock.rotateTo (old : SecretKeyBlock) (new : KeyBlock) (created : Nat) :
    Except String SignedMessage :=
  let r : Rotation := ⟨Concrete.fingerprint old.pub, Concrete.fingerprint new⟩
  match old.pub.primary.material,
      (BytesN.ofBytes? (Bytes.ofList old.primarySecret) : Option Crypto.Ed25519.Seed) with
  | .ed25519 _, some seed =>
    match signRotation seed old.pub.primary created r with
    | some m => .ok m
    | none => .error "signing failed: a primitive returned a result of the wrong size"
  | .ed25519 _, none => .error "malformed Ed25519 secret"
  | .cv25519 .., _ => .error "an encryption key cannot make signatures"

/-- The rotation tag must be in the hashed area, and the chat tag must not be, on a binary document
    signature (Stage 48, red-team F7b). -/
def checkRotationTag (sig : Signature) : Except String Unit :=
  if sig.sigType ≠ 0x00 then .error (notBinaryError sig)
  else if !sig.hasRotationTag then
    .error "the signature does not carry the lean-chat rotation tag (rotation@lean-chat=v1)"
  else if sig.hasChatTag then
    .error "the signature carries both the rotation tag and the chat tag"
  else .ok ()

/-- Verify a notice that the key `old` is succeeded by `new`: signed by `old`, with the rotation tag,
    naming both keys. -/
def verifyRotation (old new : KeyBlock) (m : SignedMessage) : Except String Rotation := do
  verifyMessage old.primary m
  checkRotationTag m.sig
  let r ← Rotation.decode m.literal.data
  if r.oldFpr ≠ Concrete.fingerprint old then throw "the notice is about another key"
  if r.newFpr ≠ Concrete.fingerprint new then throw "the notice names another key as the successor"
  return r

/-! ## Notice files -/

/-- The armor blocks in a text, each from its `BEGIN` line to the end of its `END` line. -/
def armorBlocks (s : String) : List String :=
  match s.splitOn "-----BEGIN PGP " with
  | [] | [_] => []
  | _ :: blocks => blocks.map ("-----BEGIN PGP " ++ ·)

/-- A rotation notice file: the notice armored as a message, then the new key armored. -/
def renderNoticeFile (notice : SignedMessage) (newKey : KeyBlock) : String :=
  Armor.encode { kind := .message, headers := [("Comment", "lean-chat rotation notice")],
                 data := Bytes.ofList notice.serialize } ++
  armorKey newKey

/-- Read a rotation notice file: the notice, and the new key. -/
def readNoticeFile (text : String) : Except String (SignedMessage × KeyBlock) := do
  let [noticeText, keyText] := armorBlocks text
    | throw "a rotation notice file holds two armor blocks: the notice, then the new key"
  let blk ← (Armor.decode noticeText).mapError (s!"the notice: {·}")
  unless blk.kind == .message do throw "a rotation notice file starts with the notice (a PGP MESSAGE)"
  let notice ← (readSignedMessage (Bytes.toList blk.data)).mapError (s!"the notice: {·}")
  let key ← (readKeyBlock keyText.toUTF8).mapError (s!"the new key: {·}")
  return (notice, key)

/-! ## Proofs -/

theorem rotationTag_decode : Notation.decode? rotationTag.encode = some rotationTag := by decide

theorem rotationTag_beq : (rotationTag == rotationTag) = true := by decide

theorem chatTag_ne_rotationTag : (rotationTag == chatTag) = false := by decide

theorem rotationTag_ne_chatTag : (chatTag == rotationTag) = false := by decide

theorem fingerprint_length (h : Trust.Contracts.Primitives) (k : KeyBlock) :
    (Concrete.fingerprint k).length = 32 := by
  rw [Concrete.fingerprint, ← Bytes.size_eq_length]
  exact (h.hashSizes _).2.1

/-- **A notice made by a key verifies under it**, naming the keys it was made for. -/
theorem verifyRotation_signRotation (h : Trust.Contracts.Primitives) (seed : Crypto.Ed25519.Seed)
    (pk : Crypto.Ed25519.PublicKey) (hpk : Crypto.Ed25519.publicKey seed = some pk)
    (old new : KeyBlock) (hkey : old.primary.material = .ed25519 (Bytes.toList pk.val))
    {created : Nat} {m : SignedMessage}
    (hs : signRotation seed old.primary created
      ⟨Concrete.fingerprint old, Concrete.fingerprint new⟩ = some m) :
    verifyRotation old new m = .ok ⟨Concrete.fingerprint old, Concrete.fingerprint new⟩ := by
  unfold signRotation at hs
  cases hsig : sign seed 0x00 8 (rotationSubpackets old.primary created) (issuerHints old.primary)
      (Rotation.encode ⟨Concrete.fingerprint old, Concrete.fingerprint new⟩) with
  | none => simp [hsig] at hs
  | some sig =>
    simp only [hsig, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
    subst hs
    obtain ⟨hty, hha, hhd, hun⟩ := sign_fields hsig
    have hc := verifyCrypto_sign h seed pk hpk hsig
    have hlen := BigEndian.length_encodeList 4 created
    have hdec := Rotation.decode_encode ⟨Concrete.fingerprint old, Concrete.fingerprint new⟩
      ⟨fingerprint_length h old, fingerprint_length h new⟩
    simp only [verifyRotation, verifyMessage, checkOnePass, verifyDocument, verify, hkey,
      Bytes.ofList_toList, BytesN.ofBytes?_val, hty, hha, documentHashInput, hdec]
    simp [checkSubpackets, checkIssuer, checkRotationTag, rotationSubpackets, issuerHints,
      Signature.creationTime?, Signature.hasRotationTag, Signature.hasChatTag, notations,
      Subpacket.find?, Subpacket.time?, hlen, Subpacket.issuerFingerprint, Subpacket.creationTime,
      Subpacket.issuerKeyId, Notation.subpacket, rotationTag_decode, Subpacket.creationTimeType,
      Subpacket.issuerFingerprintType, Subpacket.issuerKeyIdType, Subpacket.notationType, hhd, hun,
      hc, List.forIn_cons, List.forIn_nil, rotationTag_beq, rotationTag_ne_chatTag, bind, Except.bind, pure, Except.pure,
      hty]

/-- **A rotation notice's signature is binary** (Stage 48, F7b). -/
theorem verifyRotation_binary {old new : KeyBlock} {m : SignedMessage} {r : Rotation}
    (h : verifyRotation old new m = .ok r) : m.sig.sigType = 0x00 := by
  unfold verifyRotation at h
  cases hv : verifyMessage old.primary m with
  | error => simp [hv, bind, Except.bind] at h
  | ok u =>
    cases hc : checkRotationTag m.sig with
    | error => simp [hv, hc, bind, Except.bind] at h
    | ok u' =>
      unfold checkRotationTag at hc
      split at hc
      · cases hc
      · rename_i hb; exact Classical.not_not.mp hb

/-- **A notice is not a chat message**: its signature has no chat tag, so check 3 refuses it. -/
theorem signRotation_not_chat {seed : Crypto.Ed25519.Seed} {key : PublicKey} {created : Nat}
    {r : Rotation} {m : SignedMessage} (hs : signRotation seed key created r = some m) :
    m.sig.hasChatTag = false := by
  unfold signRotation at hs
  cases hsig : sign seed 0x00 8 (rotationSubpackets key created) (issuerHints key) r.encode with
  | none => simp [hsig] at hs
  | some sig =>
    simp only [hsig, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
    subst hs
    obtain ⟨-, -, hhd, -⟩ := sign_fields hsig
    simp [Signature.hasChatTag, hhd, rotationSubpackets, notations, Subpacket.issuerFingerprint,
      Subpacket.creationTime, Notation.subpacket, Subpacket.issuerFingerprintType,
      Subpacket.creationTimeType, Subpacket.notationType, rotationTag_decode, rotationTag_ne_chatTag]

/-- **A chat message is not a notice**: its signature has no rotation tag. -/
theorem signMessage_not_rotation {seed : Crypto.Ed25519.Seed} {key : PublicKey} {created : Nat}
    {data : List UInt8} {m : SignedMessage} (hs : signMessage seed key created data = some m) :
    m.sig.hasRotationTag = false := by
  unfold signMessage at hs
  cases hsig : sign seed 0x00 8 (messageSubpackets key created) (issuerHints key) data with
  | none => simp [hsig] at hs
  | some sig =>
    simp only [hsig, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
    subst hs
    obtain ⟨-, -, hhd, -⟩ := sign_fields hsig
    simp [Signature.hasRotationTag, hhd, messageSubpackets, notations, Subpacket.issuerFingerprint,
      Subpacket.creationTime, Notation.subpacket, Subpacket.issuerFingerprintType,
      Subpacket.creationTimeType, Subpacket.notationType, chatTag_decode, chatTag_ne_rotationTag]

end LeanChat.Protocol
