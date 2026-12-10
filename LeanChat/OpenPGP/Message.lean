import LeanChat.OpenPGP.EncryptedMessage

/-!
# The lean-chat message grammar (`docs/PLAN.md` §2.2, profile D1)

A lean-chat message is a signed message, encrypted:

```
PKESK⁺  SEIPD{ OPS  Literal  Signature }
```

* **Outside** (`parseMessage`): one or more version 3 ECDH session key packets, then one SEIPDv1
  packet, and nothing else: no compression, no marker or padding packets, no unencrypted data, no
  trailing bytes. Every PKESK must be one of our profile (`parsePkesk`), whoever it is for.
* **Inside** (`openMessage`): after decryption and the MDC check, the plaintext must be exactly a
  signed message, one-pass signature, literal data and signature (`readSignedMessage`), and nothing
  else.

The parser accepts the packet framings gpg writes (legacy headers, partial lengths); the encoder
(`Message.serialize`) writes the OpenPGP format with shortest lengths.

**Sealing** (`sealMessage`) signs the data with the chat tag (`signMessage`) and encrypts the signed message
to the recipient (`encryptParts`). It checks that the result is a valid profile message instead of
assuming it, so the proofs below can rely on it. Since Stage 48 no code runs it (`trust-report` checks
that only the protocol tags): `lean-chat dev seal` signs on its own (without a tag by default) and
encrypts with `encryptSigned`.

Proved:
* `parseMessage_serialize`: every valid message parses back from its encoding, so
  `Message.serialize_injective`: distinct messages have distinct encodings.
* `openMessage_sealMessage`: under the primitive contracts, a sealed message parses back from its bytes, the
  recipient opens it to the signed message, whose data is what was sealed, and which passes
  `verifyChatMessage` under the sender's key.
-/

namespace LeanChat.OpenPGP

open LeanChat.Crypto

/-- A lean-chat message: session keys, and the encrypted signed message (a SEIPDv1 packet body). -/
structure Message where
  pkesks : List Pkesk
  encrypted : List UInt8
  deriving Repr, DecidableEq, Inhabited

def Message.packets (m : Message) : List Packet :=
  m.pkesks.map (fun p => ⟨1, p.serialize⟩) ++ [⟨18, m.encrypted⟩]

def Message.serialize (m : Message) : List UInt8 := serializeAll m.packets

def Message.Valid (m : Message) : Prop :=
  m.pkesks ≠ [] ∧ (∀ p ∈ m.pkesks, p.Valid) ∧ m.encrypted.head? = some 1 ∧ ∀ q ∈ m.packets, q.Valid

instance (m : Message) : Decidable m.Valid := by
  unfold Message.Valid Pkesk.Valid Packet.Valid; infer_instance

instance (sm : SignedMessage) : Decidable sm.Valid := by
  unfold SignedMessage.Valid OnePassSig.Valid Literal.Valid Signature.Valid RawSubpacket.Valid Packet.Valid
  infer_instance

/-! ## Reading -/

/-- A PKESK body, with the error as a string. -/
def parsePkeskString (body : List UInt8) : Except String Pkesk :=
  match parsePkesk body with
  | .ok p => .ok p
  | .error e => .error s!"session key packet: {e}"

/-- Read a message from its packets: PKESK⁺ SEIPDv1, strictly. -/
def parseMessagePackets (ps : List Packet) : Except String Message := do
  let (bodies, encrypted) ← splitEncrypted ps
  if encrypted.head? ≠ some 1 then
    throw "unsupported encrypted data version (lean-chat supports version 1, with MDC)"
  let pkesks ← bodies.mapM parsePkeskString
  return ⟨pkesks, encrypted⟩

/-- Read a message from its bytes (binary, not armored). -/
def parseMessage (input : List UInt8) : Except String Message :=
  match parsePackets input with
  | .ok infos => parseMessagePackets (infos.map (·.packet))
  | .error e => .error s!"malformed packet stream {e}"

/-! ## Sealing and opening -/

/-- Sign `data` with the sender's seed (with the chat tag), and encrypt the signed message to the
    recipient's encryption subkey. -/
def sealMessage (seed : Ed25519.Seed) (sender recipient : PublicKey) (rnd : EncryptionRandomness)
    (created : Nat) (data : List UInt8) : Option Message := do
  let sm ← signMessage seed sender created data
  if ¬ sm.Valid then none
  let (p, body) ← encryptParts recipient rnd sm.serialize
  let m : Message := ⟨[p], body⟩
  if ¬ m.Valid then none
  return m

/-- Encrypt a signed message to the recipient's encryption subkey (`lean-chat dev seal`, Stage 48):
    as `sealMessage`, for a message signed beforehand. -/
def encryptSigned (sm : SignedMessage) (recipient : PublicKey) (rnd : EncryptionRandomness) :
    Option Message := do
  if ¬ sm.Valid then none
  let (p, body) ← encryptParts recipient rnd sm.serialize
  let m : Message := ⟨[p], body⟩
  if ¬ m.Valid then none
  return m

/-- Decrypt a message with our secret encryption subkeys and read the signed message inside. The
    signature is not checked here: the caller knows which key should have made it. -/
def openMessage (keys : List SecretKey) (m : Message) : Except String SignedMessage := do
  let plain ← decryptPackets keys m.packets
  match readSignedMessage plain with
  | .ok sm => .ok sm
  | .error e => .error s!"inside the encrypted data: {e}"

/-! ## Proofs -/

theorem mapM_parsePkeskString (l : List Pkesk) (hv : ∀ p ∈ l, p.Valid) :
    (l.map Pkesk.serialize).mapM parsePkeskString = .ok l := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    have hp : parsePkeskString p.serialize = .ok p := by
      simp [parsePkeskString, parsePkesk_serialize p (hv p (by simp))]
    have hr := ih (fun q hq => hv q (by simp [hq]))
    simp [List.mapM_cons, hp, hr, bind, Except.bind, pure, Except.pure]

theorem parseMessagePackets_packets (m : Message) (hv : m.Valid) :
    parseMessagePackets m.packets = .ok m := by
  obtain ⟨hne, hpk, hver, _⟩ := hv
  have hall : (m.pkesks.map (fun p => (⟨1, p.serialize⟩ : Packet))).all (·.tag == 1) = true := by
    simp
  have hany : (m.pkesks.map (fun p => (⟨1, p.serialize⟩ : Packet))).any (·.tag == 3) = false := by
    simp
  have hemp : (m.pkesks.map (fun p => (⟨1, p.serialize⟩ : Packet))).isEmpty = false := by
    cases h : m.pkesks with
    | nil => exact absurd h hne
    | cons _ _ => simp
  have hsplit : splitEncrypted m.packets = .ok (m.pkesks.map Pkesk.serialize, m.encrypted) := by
    simp only [splitEncrypted, Message.packets, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.reverse_reverse, hany, hemp, hall]
    simp [Function.comp_def]
  simp [parseMessagePackets, hsplit, hver, mapM_parsePkeskString m.pkesks hpk, bind, Except.bind, pure,
    Except.pure]

/-- Every valid message parses back from its encoding. -/
theorem parseMessage_serialize (m : Message) (hv : m.Valid) : parseMessage m.serialize = .ok m := by
  have h := parsePackets_serializeAll m.packets hv.2.2.2
  unfold parseMessage Message.serialize
  cases hp : parsePackets (serializeAll m.packets) with
  | error e => simp [hp, Except.map] at h
  | ok infos =>
    simp only [hp, Except.map, Except.ok.injEq] at h
    simp [h, parseMessagePackets_packets m hv]

/-- Distinct valid messages have distinct encodings. -/
theorem Message.serialize_injective {m₁ m₂ : Message} (h₁ : m₁.Valid) (h₂ : m₂.Valid)
    (he : m₁.serialize = m₂.serialize) : m₁ = m₂ := by
  have e₁ := parseMessage_serialize m₁ h₁
  rw [he, parseMessage_serialize m₂ h₂] at e₁
  exact (Except.ok.inj e₁).symm

theorem signMessage_literal {seed : Ed25519.Seed} {key : PublicKey} {created : Nat}
    {data : List UInt8} {sm : SignedMessage} (h : signMessage seed key created data = some sm) :
    sm.literal = ⟨0x62, [], created, data⟩ := by
  unfold signMessage at h
  cases hs : sign seed 0x00 8 (messageSubpackets key created) (issuerHints key) data with
  | none => simp [hs] at h
  | some sig =>
    simp only [hs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
    subst h; rfl

/-- **Sealing and opening.** Let the sender's key be the Ed25519 key of `seed`, and let `k` be the
    recipient's secret ECDH subkey, with point `R = X25519(s, 9)`. Whatever `sealMessage` produces parses back
    from its bytes, and `k` opens it to a signed message carrying exactly the sealed data, which passes
    `verifyChatMessage` under the sender's key: it verifies, and carries the chat tag. -/
theorem openMessage_sealMessage (h : Trust.Contracts.Primitives)
    (seed : Ed25519.Seed) (pk : Ed25519.PublicKey) (hpk : Ed25519.publicKey seed = some pk)
    (sender : PublicKey) (hsender : sender.material = .ed25519 (Bytes.toList pk.val))
    (s : X25519.Scalar) (R : X25519.Point) (hR : X25519.publicKey s = some R)
    (k : SecretKey) (hsec : k.secret = Bytes.toList s.val) {kh kc : UInt8}
    (hmat : k.pub.material = .cv25519 (Bytes.toList R.val) kh kc)
    (rnd : EncryptionRandomness) {created : Nat} {data : List UInt8} {m : Message}
    (hs : sealMessage seed sender k.pub rnd created data = some m) :
    parseMessage m.serialize = .ok m ∧
    ∃ sm, openMessage [k] m = .ok sm ∧ sm.literal.data = data ∧ verifyChatMessage sender sm = .ok () := by
  unfold sealMessage at hs
  simp only [Option.bind_eq_bind] at hs
  cases hsm : signMessage seed sender created data with
  | none => simp [hsm] at hs
  | some sm =>
    simp only [hsm, Option.bind_some] at hs
    by_cases hsv : sm.Valid
    · cases hep : encryptParts k.pub rnd sm.serialize with
      | none => simp [hsv, hep] at hs
      | some pb =>
        obtain ⟨p, body⟩ := pb
        by_cases hmv : (⟨[p], body⟩ : Message).Valid
        · simp only [hsv, not_true_eq_false, ↓reduceIte, hep, Option.bind_some, hmv,
            Option.pure_def, Option.some.injEq] at hs
          subst hs
          refine ⟨parseMessage_serialize _ hmv, sm, ?_, ?_, ?_⟩
          · have hd := (decryptPackets_encryptParts h s R hR k hsec hmat rnd hep).2
            have hpk' : (⟨[p], body⟩ : Message).packets = [⟨1, p.serialize⟩, ⟨18, body⟩] := rfl
            simp [openMessage, hpk', hd, readSignedMessage_serialize sm hsv, bind, Except.bind]
          · rw [signMessage_literal hsm]
          · exact verifyChatMessage_signMessage h seed pk hpk sender hsender hsm
        · simp [hsv, hep, hmv] at hs
    · simp [hsv] at hs

end LeanChat.OpenPGP
