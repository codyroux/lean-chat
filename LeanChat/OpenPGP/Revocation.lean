import LeanChat.OpenPGP.SignedMessage
import LeanChat.OpenPGP.KeyFile

/-!
# Key revocations (`docs/PLAN.md` §10.4, D18, Stage 41)

A key is revoked by a **key revocation signature** (type `0x20`): the key signs its own primary key
(the same hashed data as a direct-key signature, `keyHashInput`), with a creation time and a reason
(subpacket 29: a code and a UTF-8 description). It is the format gpg uses, so a certificate made by
gpg revokes a key in lean-chat, and one made by lean-chat revokes it in gpg.

A revocation needs no protection from forgery to be safe: whoever can make one can only stop the key
being used. lean-chat refuses everything from a revoked key, whatever the reason (D20); the reason
matters only for keys pinned by rotation from it (D23, Stage 42).

A **revocation certificate** is a single signature packet, armored as a public key block, as gpg
writes them. gpg also writes one when it makes a key, with explanatory text before the armor and a
`:` before its `BEGIN` line so that it is not imported by accident; `readRevocation` reads both.

Proved:
* `verifyRevocation_makeRevocation`: a revocation made with a key's seed verifies under the key
  (primitive contracts).
* `readRevocationBytes_serialize`: a certificate reads back as the signature it holds.
-/

namespace LeanChat.OpenPGP

/-! ## Reasons -/

/-- Reason codes (RFC 9580 §5.2.3.31). -/
def RevocationReason.noReason : UInt8 := 0
def RevocationReason.superseded : UInt8 := 1
def RevocationReason.compromised : UInt8 := 2
def RevocationReason.retired : UInt8 := 3

def revocationReasonName : UInt8 → String
  | 0 => "no reason specified"
  | 1 => "the key was superseded"
  | 2 => "the key was compromised"
  | 3 => "the key is no longer used"
  | c => s!"reason {c.toNat}"

/-- The reason a revocation gives: its code and description, if it has the subpacket. -/
def Signature.revocationReason? (sig : Signature) : Option (UInt8 × List UInt8) :=
  match Subpacket.find? sig.hashed Subpacket.reasonForRevocationType with
  | some (c :: text) => some (c, text)
  | _ => none

/-- Whether a revocation says the key may have fallen into other hands: compromised, or no reason
    given. Superseded and retired keys were given up, not lost (D23). -/
def Signature.revokedForCompromise (sig : Signature) : Bool :=
  match sig.revocationReason? with
  | some (c, _) => c != RevocationReason.superseded && c != RevocationReason.retired
  | none => true

/-- The reason, for people. -/
def Signature.revocationText (sig : Signature) : String :=
  match sig.revocationReason? with
  | some (c, []) => revocationReasonName c
  | some (c, text) => s!"{revocationReasonName c}: {(String.fromUTF8? (Bytes.ofList text)).getD "?"}"
  | none => revocationReasonName 0

/-! ## Making and verifying -/

/-- The hashed subpackets of our revocations: issuer fingerprint, creation time, reason. -/
def revocationSubpackets (key : PublicKey) (created : Nat) (code : UInt8) (text : List UInt8) :
    List RawSubpacket :=
  [Subpacket.issuerFingerprint (Bytes.toList key.fingerprint), Subpacket.creationTime created,
   Subpacket.reasonForRevocation code text]

/-- Revoke `key` with its Ed25519 seed, at time `created`, for reason `code` described by `text`. -/
def makeRevocation (seed : Crypto.Ed25519.Seed) (key : PublicKey) (created : Nat) (code : UInt8)
    (text : List UInt8) : Option Signature :=
  sign seed 0x20 8 (revocationSubpackets key created code text) (issuerHints key) (keyHashInput key)

/-- Revoke the key of a secret key block. -/
def SecretKeyBlock.revoke (b : SecretKeyBlock) (created : Nat) (code : UInt8) (text : List UInt8) :
    Except String Signature :=
  match b.pub.primary.material,
      (BytesN.ofBytes? (Bytes.ofList b.primarySecret) : Option Crypto.Ed25519.Seed) with
  | .ed25519 _, some seed =>
    match makeRevocation seed b.pub.primary created code text with
    | some sig => .ok sig
    | none => .error "signing failed: a primitive returned a result of the wrong size"
  | .ed25519 _, none => .error "malformed Ed25519 secret"
  | .cv25519 .., _ => .error "an encryption key cannot make signatures"

/-- Verify that `sig` revokes `key`: a key revocation, made by the key, over the key. -/
def verifyRevocation (key : PublicKey) (sig : Signature) : Except String Unit := do
  if sig.sigType ≠ 0x20 then throw s!"not a key revocation but a {sigTypeName sig.sigType} signature"
  verify key sig (keyHashInput key)

/-- The revocations of a key block that verify: its direct-key signatures that revoke its primary
    key. -/
def KeyBlock.revocations (b : KeyBlock) : List Signature :=
  b.directSigs.filterMap fun p =>
    match parseSignature p.body with
    | .ok sig => if (verifyRevocation b.primary sig).toBool then some sig else none
    | .error _ => none

/-- A key block with a revocation added after its primary key, as gpg stores and exports it. -/
def KeyBlock.addRevocation (b : KeyBlock) (sig : Signature) : KeyBlock :=
  { b with directSigs := b.directSigs ++ [⟨2, sig.serialize⟩] }

/-! ## Certificates -/

/-- A revocation certificate: the one signature packet. -/
def revocationPackets (sig : Signature) : List Packet := [⟨2, sig.serialize⟩]

/-- A certificate as armor, as gpg writes them. -/
def armorRevocation (sig : Signature) : String :=
  Armor.encode { kind := .publicKey, headers := [("Comment", "This is a revocation certificate")],
                 data := Bytes.ofList (serializeAll (revocationPackets sig)) }

/-- Read a certificate from its packets' bytes: exactly one signature packet, a key revocation. -/
def readRevocationBytes (data : List UInt8) : Except String Signature := do
  let infos ← (parsePackets data).mapError (s!"malformed packet stream {·}")
  let [i] := infos | throw s!"a revocation certificate has one packet, this has {infos.length}"
  if i.packet.tag ≠ 2 then throw s!"a revocation certificate is a signature packet, not a {tagName i.packet.tag} packet"
  let sig ← (parseSignature i.packet.body).mapError (s!"malformed signature: {·}")
  if sig.sigType ≠ 0x20 then throw s!"not a key revocation but a {sigTypeName sig.sigType} signature"
  return sig

/-- Text from the first armor `BEGIN` line on, with a `:` in front of it removed (gpg's guard). -/
def fromArmorStart (s : String) : String :=
  match s.splitOn ":-----BEGIN PGP " with
  | [_] => s
  | _ :: rest => "-----BEGIN PGP " ++ ":-----BEGIN PGP ".intercalate rest
  | [] => s

/-- Read a revocation certificate from a file's bytes: binary, armored, or as gpg writes them ahead. -/
def readRevocation (raw : ByteArray) : Except String Signature := do
  let raw' := match String.fromUTF8? raw with
    | some s => (fromArmorStart s).toUTF8
    | none => raw
  readRevocationBytes (Bytes.toList (← Dump.binaryOrArmored raw'))

/-! ## Proofs -/

/-- A revocation made with a key's seed verifies under that key. -/
theorem verifyRevocation_makeRevocation (h : Trust.Contracts.Primitives) (seed : Crypto.Ed25519.Seed)
    (pk : Crypto.Ed25519.PublicKey) (hpk : Crypto.Ed25519.publicKey seed = some pk)
    (key : PublicKey) (hkey : key.material = .ed25519 (Bytes.toList pk.val))
    {created : Nat} {code : UInt8} {text : List UInt8} {sig : Signature}
    (hs : makeRevocation seed key created code text = some sig) :
    verifyRevocation key sig = .ok () := by
  obtain ⟨hty, hha, hhd, hun⟩ := sign_fields hs
  have hc := verifyCrypto_sign h seed pk hpk hs
  have hlen := BigEndian.length_encodeList 4 created
  simp only [verifyRevocation, verify, hkey, Bytes.ofList_toList, BytesN.ofBytes?_val, hty]
  simp [checkSubpackets, checkIssuer, revocationSubpackets, issuerHints, Signature.creationTime?,
    Subpacket.find?, Subpacket.time?, hlen, Subpacket.issuerFingerprint, Subpacket.creationTime,
    Subpacket.issuerKeyId, Subpacket.reasonForRevocation, Subpacket.creationTimeType,
    Subpacket.issuerFingerprintType, Subpacket.issuerKeyIdType, Subpacket.reasonForRevocationType,
    hhd, hun, hc, List.forIn_cons, List.forIn_nil]

/-- A certificate reads back as the revocation it holds. -/
theorem readRevocationBytes_serialize {sig : Signature} (hv : sig.Valid)
    (hl : sig.serialize.length < 2 ^ 32) (hty : sig.sigType = 0x20) :
    readRevocationBytes (serializeAll (revocationPackets sig)) = .ok sig := by
  have hp := parsePackets_serializeAll (revocationPackets sig)
    (by simp [revocationPackets, Packet.Valid, hl])
  cases hq : parsePackets (serializeAll (revocationPackets sig)) with
  | error e => simp [hq, Except.map] at hp
  | ok infos =>
    simp only [hq, Except.map, Except.ok.injEq] at hp
    cases infos with
    | nil => simp [revocationPackets] at hp
    | cons i rest =>
      cases rest with
      | cons => simp [revocationPackets] at hp
      | nil =>
        simp only [List.map_cons, List.map_nil, revocationPackets, List.cons.injEq, and_true] at hp
        simp [readRevocationBytes, hq, Except.mapError, hp, parseSignature_serialize sig hv, hty,
          bind, Except.bind, pure, Except.pure]

end LeanChat.OpenPGP
