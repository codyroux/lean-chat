import LeanChat.OpenPGP.Literal
import LeanChat.OpenPGP.OnePass
import LeanChat.OpenPGP.Signature
import LeanChat.OpenPGP.SecretKey

/-!
# Signed messages (RFC 9580 §10.3)

A signed message is three packets:

```
One-Pass Signature       announces the signature: type, hash, signer's key ID
Literal Data             the signed data
Signature                a document signature (type 0x00 or 0x01) over the literal data
```

This is what `gpg --sign -z 0` writes. lean-chat reads exactly this sequence and nothing else; in
particular compressed messages (gpg's default without `-z 0`) are refused.

**What we write** (`signMessage`): a binary document signature (0x00) with SHA2-256, whose hashed area
holds the issuer fingerprint, the creation time and the **chat tag** `protocol@lean-chat=v1`
(`docs/PLAN.md` §2.2); the unhashed area holds the issuer key ID. The literal packet has format `b`, no
file name, and the creation time as its date.

**What we check** (`verifyMessage`): the signature verifies over the literal data (`verifyDocument`),
and the one-pass packet agrees with it. `verifyChatMessage` also requires the chat tag in the hashed
area (check 3 of §2.2): a signature anyone made with `gpg --sign` verifies as a signed message, but it
is not a chat message.

The literal packet's format, file name and date are not covered by the signature (RFC 9580 §5.2.4),
so nothing here depends on them.

Proved:
* `parseSignedMessage_packets` and `readSignedMessage_serialize`: every valid signed message reads
  back from its packets and from its bytes.
* `verifyChatMessage_signMessage`: under the primitive contracts, a message signed by `signMessage`
  with a key's secret passes `verifyChatMessage` under that key: it verifies and carries the tag.
-/

namespace LeanChat.OpenPGP

/-- A signed message: one-pass signature, literal data, signature. -/
structure SignedMessage where
  onePass : OnePassSig
  literal : Literal
  sig : Signature
  deriving Repr, DecidableEq, Inhabited

def SignedMessage.packets (m : SignedMessage) : List Packet :=
  [⟨4, m.onePass.serialize⟩, ⟨11, m.literal.serialize⟩, ⟨2, m.sig.serialize⟩]

def SignedMessage.serialize (m : SignedMessage) : List UInt8 := serializeAll m.packets

def SignedMessage.Valid (m : SignedMessage) : Prop :=
  m.onePass.Valid ∧ m.literal.Valid ∧ m.sig.Valid ∧ (∀ p ∈ m.packets, p.Valid)

/-! ## Reading -/

/-- The tag names of a packet sequence, for error messages. -/
def tagList (ps : List Packet) : String := ", ".intercalate (ps.map (tagName ·.tag))

/-- Read a signed message from its packets: exactly One-Pass Signature, Literal Data, Signature. -/
def parseSignedMessage (ps : List Packet) : Except String SignedMessage :=
  match ps with
  | [o, l, s] =>
    if o.tag = 4 ∧ l.tag = 11 ∧ s.tag = 2 then
      match parseOnePass o.body, parseLiteral l.body, parseSignature s.body with
      | .ok onePass, .ok literal, .ok sig => .ok { onePass, literal, sig }
      | .error e, _, _ => .error s!"one-pass signature: {e}"
      | _, .error e, _ => .error s!"literal data: {e}"
      | _, _, .error e => .error s!"signature: {e}"
    else .error s!"not a signed message: expected One-Pass Signature, Literal Data, Signature; found {tagList ps}"
  | _ =>
    if ps.any (·.tag == 8) then
      .error "compressed messages are not supported (lean-chat never compresses; with gpg, sign with -z 0)"
    else .error s!"not a signed message: expected One-Pass Signature, Literal Data, Signature; found {tagList ps}"

/-- Read a signed message from its bytes (binary, not armored). -/
def readSignedMessage (input : List UInt8) : Except String SignedMessage :=
  match parsePackets input with
  | .ok infos => parseSignedMessage (infos.map (·.packet))
  | .error e => .error s!"malformed packet stream {e}"

/-! ## Signing -/

/-- The hashed subpackets of our message signatures: issuer fingerprint, creation time, chat tag. -/
def messageSubpackets (key : PublicKey) (created : Nat) : List RawSubpacket :=
  [Subpacket.issuerFingerprint (Bytes.toList key.fingerprint), Subpacket.creationTime created,
   chatTag.subpacket]

/-- Sign `data` with the Ed25519 seed of `key`, at time `created`: a tagged signed message. -/
def signMessage (seed : Crypto.Ed25519.Seed) (key : PublicKey) (created : Nat) (data : List UInt8) :
    Option SignedMessage := do
  let sig ← sign seed 0x00 8 (messageSubpackets key created) (issuerHints key) data
  return { onePass := ⟨0x00, 8, Bytes.toList key.keyId, true⟩,
           literal := ⟨0x62, [], created, data⟩, sig }

/-- Sign with a secret key; fails if it is not an Ed25519 signing key. With the chat tag: only the
    protocol (`Concrete.scheme`, for `compose`) and the guarded developer signing
    (`Protocol.DevSign`) may call it, which `trust-report` checks (Stage 48, red-team F3). -/
def SecretKey.signMessage (k : SecretKey) (created : Nat) (data : List UInt8) :
    Except String SignedMessage :=
  match k.pub.material, (BytesN.ofBytes? (Bytes.ofList k.secret) : Option Crypto.Ed25519.Seed) with
  | .ed25519 _, some seed =>
    match OpenPGP.signMessage seed k.pub created data with
    | some m => .ok m
    | none => .error "signing failed: a primitive returned a result of the wrong size"
  | .ed25519 _, none => .error "malformed Ed25519 secret"
  | .cv25519 .., _ => .error "an encryption key cannot make signatures"

/-- The hashed subpackets of a signature without a lean-chat tag (Stage 48): issuer fingerprint and
    creation time. -/
def plainSubpackets (key : PublicKey) (created : Nat) : List RawSubpacket :=
  [Subpacket.issuerFingerprint (Bytes.toList key.fingerprint), Subpacket.creationTime created]

/-- Sign `data` with the Ed25519 seed of `key`, at time `created`, **without** a lean-chat tag: what
    `lean-chat dev pgp-sign` and `dev seal` make by default (Stage 48). As `gpg --sign` makes. -/
def signPlainMessage (seed : Crypto.Ed25519.Seed) (key : PublicKey) (created : Nat) (data : List UInt8) :
    Option SignedMessage := do
  let sig ← sign seed 0x00 8 (plainSubpackets key created) (issuerHints key) data
  return { onePass := ⟨0x00, 8, Bytes.toList key.keyId, true⟩,
           literal := ⟨0x62, [], created, data⟩, sig }

/-- `signPlainMessage` with a secret key; fails if it is not an Ed25519 signing key. -/
def SecretKey.signPlain (k : SecretKey) (created : Nat) (data : List UInt8) :
    Except String SignedMessage :=
  match k.pub.material, (BytesN.ofBytes? (Bytes.ofList k.secret) : Option Crypto.Ed25519.Seed) with
  | .ed25519 _, some seed =>
    match OpenPGP.signPlainMessage seed k.pub created data with
    | some m => .ok m
    | none => .error "signing failed: a primitive returned a result of the wrong size"
  | .ed25519 _, none => .error "malformed Ed25519 secret"
  | .cv25519 .., _ => .error "an encryption key cannot make signatures"

/-! ## Verifying -/

/-- The one-pass packet must announce this signature, by this key, as the only one. -/
def checkOnePass (key : PublicKey) (m : SignedMessage) : Except String Unit := do
  if !m.onePass.last then throw "nested one-pass signatures are not supported (one signature per message)"
  if m.onePass.sigType ≠ m.sig.sigType then
    throw "the one-pass signature announces a different signature type than the signature has"
  if m.onePass.hashAlgo ≠ m.sig.hashAlgo then
    throw "the one-pass signature announces a different hash algorithm than the signature uses"
  if m.onePass.keyId ≠ Bytes.toList key.keyId then
    throw s!"the one-pass signature names key ID {upperHex (Bytes.ofList m.onePass.keyId)}, not {upperHex key.keyId}"

/-- Verify a signed message made by `key`: the signature over the literal data, and the one-pass
    packet. Says nothing about the chat tag. -/
def verifyMessage (key : PublicKey) (m : SignedMessage) : Except String Unit := do
  checkOnePass key m
  verifyDocument key m.sig m.literal.data

/-- The error for a signature that is not binary. -/
def notBinaryError (sig : Signature) : String :=
  s!"a lean-chat signature must be a binary document signature (type 0x00), not type 0x{upperHex (ByteArray.mk #[sig.sigType])}"

/-- The chat tag must be in the hashed area (`docs/PLAN.md` §2.2, check 3), on a binary document
    signature (Stage 48, red-team F7b: a text signature, type 0x01, also verifies over the data with
    its line endings changed). -/
def checkChatTag (sig : Signature) : Except String Unit :=
  if sig.sigType ≠ 0x00 then .error (notBinaryError sig)
  else if sig.hasChatTag then .ok ()
  else if (notations sig.unhashed).contains chatTag then
    .error "the lean-chat tag is only in the unhashed area, which the signature does not cover"
  else .error "the signature does not carry the lean-chat tag (protocol@lean-chat=v1): it was not made for lean-chat"

/-- Verify a signed message as a lean-chat message: `verifyMessage`, and the chat tag. -/
def verifyChatMessage (key : PublicKey) (m : SignedMessage) : Except String Unit := do
  verifyMessage key m
  checkChatTag m.sig

/-! ## Proofs -/

/-- **A chat signature is binary** (Stage 48, F7b): whatever passes check 3 has type 0x00. -/
theorem checkChatTag_binary {sig : Signature} (h : checkChatTag sig = .ok ()) : sig.sigType = 0x00 := by
  unfold checkChatTag at h
  split at h
  · cases h
  · rename_i hb; exact Classical.not_not.mp hb

theorem parseSignedMessage_packets (m : SignedMessage) (hv : m.Valid) :
    parseSignedMessage m.packets = .ok m := by
  obtain ⟨ho, hl, hs, _⟩ := hv
  simp [parseSignedMessage, SignedMessage.packets, parseOnePass_serialize _ ho,
    parseLiteral_serialize _ hl, parseSignature_serialize _ hs]

/-- Every valid signed message reads back from its bytes. -/
theorem readSignedMessage_serialize (m : SignedMessage) (hv : m.Valid) :
    readSignedMessage m.serialize = .ok m := by
  have h := parsePackets_serializeAll m.packets hv.2.2.2
  unfold readSignedMessage SignedMessage.serialize
  cases hp : parsePackets (serializeAll m.packets) with
  | error e => simp [hp, Except.map] at h
  | ok infos =>
    simp only [hp, Except.map, Except.ok.injEq] at h
    simp [h, parseSignedMessage_packets m hv]

/-- What `sign` puts in a signature: the type, hash algorithm and areas it was given. -/
theorem sign_fields {seed : Crypto.Ed25519.Seed} {sigType hashAlgo : UInt8}
    {hashed unhashed : List RawSubpacket} {data : List UInt8} {sig : Signature}
    (h : sign seed sigType hashAlgo hashed unhashed data = some sig) :
    sig.sigType = sigType ∧ sig.hashAlgo = hashAlgo ∧ sig.hashed = hashed ∧ sig.unhashed = unhashed := by
  unfold sign at h
  cases hd : digest? sigType hashAlgo hashed data with
  | none => simp [hd] at h
  | some d =>
    cases he : Crypto.Ed25519.sign seed d with
    | none => simp [hd, he] at h
    | some e =>
      simp only [hd, he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      subst h; exact ⟨rfl, rfl, rfl, rfl⟩

theorem chatTag_decode : Notation.decode? chatTag.encode = some chatTag := by decide

theorem chatTag_beq : (chatTag == chatTag) = true := by decide

/-- A message signed by `signMessage` verifies under the signer's key and carries the chat tag. -/
theorem verifyChatMessage_signMessage (h : Trust.Contracts.Primitives) (seed : Crypto.Ed25519.Seed)
    (pk : Crypto.Ed25519.PublicKey) (hpk : Crypto.Ed25519.publicKey seed = some pk)
    (key : PublicKey) (hkey : key.material = .ed25519 (Bytes.toList pk.val))
    {created : Nat} {data : List UInt8} {m : SignedMessage}
    (hs : signMessage seed key created data = some m) :
    verifyChatMessage key m = .ok () := by
  unfold signMessage at hs
  cases hsig : sign seed 0x00 8 (messageSubpackets key created) (issuerHints key) data with
  | none => simp [hsig] at hs
  | some sig =>
    simp only [hsig, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
    subst hs
    obtain ⟨hty, hha, hhd, hun⟩ := sign_fields hsig
    have hc := verifyCrypto_sign h seed pk hpk hsig
    have hlen := BigEndian.length_encodeList 4 created
    simp only [verifyChatMessage, verifyMessage, checkOnePass, verifyDocument, verify, hkey,
      Bytes.ofList_toList, BytesN.ofBytes?_val, hty, hha, documentHashInput]
    simp [checkSubpackets, checkIssuer, checkChatTag, messageSubpackets, issuerHints,
      Signature.creationTime?, Signature.hasChatTag, notations, Subpacket.find?, Subpacket.time?, hlen,
      Subpacket.issuerFingerprint, Subpacket.creationTime, Subpacket.issuerKeyId, Notation.subpacket,
      chatTag_decode, Subpacket.creationTimeType, Subpacket.issuerFingerprintType, Subpacket.issuerKeyIdType,
      Subpacket.notationType, hhd, hun, hc, List.forIn_cons, List.forIn_nil, chatTag_beq, hty]
    rfl

/-- **A plain signature carries no lean-chat tag** (Stage 48, F3): neither the chat tag nor the
    rotation tag, so what `dev pgp-sign` and `dev seal` make by default fails check 3. -/
theorem signPlainMessage_no_tags {seed : Crypto.Ed25519.Seed} {key : PublicKey} {created : Nat}
    {data : List UInt8} {m : SignedMessage} (hs : signPlainMessage seed key created data = some m) :
    m.sig.hasChatTag = false ∧ m.sig.hasRotationTag = false ∧ m.literal.data = data := by
  unfold signPlainMessage at hs
  cases hsig : sign seed 0x00 8 (plainSubpackets key created) (issuerHints key) data with
  | none => simp [hsig] at hs
  | some sig =>
    simp only [hsig, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
    subst hs
    obtain ⟨-, -, hhd, -⟩ := sign_fields hsig
    simp [Signature.hasChatTag, Signature.hasRotationTag, hhd, plainSubpackets, notations,
      Subpacket.issuerFingerprint, Subpacket.creationTime, Subpacket.issuerFingerprintType,
      Subpacket.creationTimeType, Subpacket.notationType]

theorem SecretKey.signPlain_no_tags {k : SecretKey} {created : Nat} {data : List UInt8}
    {m : SignedMessage} (hs : k.signPlain created data = .ok m) :
    m.sig.hasChatTag = false ∧ m.sig.hasRotationTag = false ∧ m.literal.data = data := by
  unfold SecretKey.signPlain at hs
  split at hs
  · split at hs
    · rename_i hp; cases hs; exact signPlainMessage_no_tags hp
    · cases hs
  · cases hs
  · cases hs

end LeanChat.OpenPGP
