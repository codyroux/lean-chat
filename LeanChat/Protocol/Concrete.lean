import Lean.Data.Json
import LeanChat.OpenPGP.Message
import LeanChat.OpenPGP.KeyGen
import LeanChat.Protocol.Core
import LeanChat.Util.Hex

/-!
# The concrete protocol: `Core` over OpenPGP

`scheme` instantiates `Protocol.Scheme` with bytes and the OpenPGP profile:

* keys are transferable keys (`KeyBlock`, `SecretKeyBlock`); a key's fingerprint is its lean-chat
  fingerprint (D7), the SHA-256 of its primary key;
* the payload is the envelope's encoding (`Envelope.encode`); encoding refuses invalid envelopes;
* signing makes a signed message with the chat tag (`SecretKey.signMessage`), by the primary key;
* sealing encrypts it to the recipient's encryption subkey (`KeyBlock.encryptionKey`, `encryptParts`) as
  a profile message; unsealing reads a message strictly (`parseMessage`) and decrypts it with our
  decryption subkeys (`openMessage`).

`compose` and `receive` are `Core.compose` and `Core.receive` at this scheme. What `receive` needs besides
the message: the contacts, each pinned under the fingerprint the user checked (`Contacts`), and the
seen-set (`SeenSet`), which `record` extends after every accepted message. The seen-set has a JSON form,
for the client store (Stage 15).

Proved:
* `correct`: under the primitive contracts, `scheme` is `Scheme.Correct` for keys as lean-chat makes them
  (a consistent Ed25519 primary key; one consistent ECDH subkey, the one the public key offers for
  encryption). With `Core.receive_compose`: `receive_compose`, the recipient accepts what the sender
  composed.
* `SeenSet.contains_record`: after `record`, the message's id is in the seen-set, so by
  `Core.receive_not_seen` it is never accepted again.
-/

namespace LeanChat.Protocol.Concrete

open LeanChat.OpenPGP LeanChat.Crypto

/-- Why an envelope cannot be encoded. -/
def envelopeProblem (e : ByteEnvelope) : String :=
  if e.fromFpr.length ≠ 32 then "the sender fingerprint is not 32 bytes"
  else if e.toFpr.length ≠ 32 then "the recipient fingerprint is not 32 bytes"
  else if e.msgId.length ≠ 16 then "the message id is not 16 bytes"
  else if e.timestamp ≥ 2 ^ 64 then "the time does not fit in 64 bits"
  else if e.body.length ≥ 2 ^ 32 then "the message is too long"
  else "the message is not valid UTF-8 text"

def encodeEnvelope (e : ByteEnvelope) : Except String (List UInt8) :=
  if e.Valid then .ok e.encode else .error (envelopeProblem e)

def decodeEnvelope (p : List UInt8) : Except String ByteEnvelope :=
  match Envelope.decode p with
  | .ok e => .ok e
  | .error err => .error s!"envelope: {err}"

def fingerprint (k : KeyBlock) : List UInt8 := Bytes.toList k.primary.chatFingerprint

/-- Encrypt a signed message to the recipient's encryption subkey, as a profile message. -/
def sealSigned (to : KeyBlock) (rnd : EncryptionRandomness) (sm : SignedMessage) :
    Except String (List UInt8) :=
  if ¬ sm.Valid then .error "the signed message is not of the lean-chat profile"
  else match to.encryptionKey with
    | .error err => .error err
    | .ok sub =>
      match encryptParts sub rnd sm.serialize with
      | none => .error "encryption failed: a primitive returned a result of the wrong size"
      | some (p, body) =>
        let m : Message := ⟨[p], body⟩
        if m.Valid then .ok m.serialize else .error "the encrypted message is not of the lean-chat profile"

/-- Read a message strictly and decrypt it with our decryption subkeys. -/
def unsealBytes (me : SecretKeyBlock) (w : List UInt8) : Except String SignedMessage :=
  (parseMessage w).bind (openMessage me.decryptionKeys)

/-- The protocol's scheme over OpenPGP. -/
def scheme : Scheme where
  Wire := List UInt8
  PubKey := KeyBlock
  SecKey := SecretKeyBlock
  Fpr := List UInt8
  MsgId := List UInt8
  Time := Nat
  Body := List UInt8
  Rand := EncryptionRandomness
  Payload := List UInt8
  Signed := SignedMessage
  pubOf b := b.pub
  fingerprint := fingerprint
  encode := encodeEnvelope
  decode := decodeEnvelope
  sign b t p := b.primary.signMessage t p
  content sm := .ok sm.literal.data
  verify k sm := verifyMessage k.primary sm
  checkTag sm := checkChatTag sm.sig
  sealFor := sealSigned
  unsealWith := unsealBytes

/-! ## Contacts and the seen-set -/

/-- Contacts: each key pinned under the lean-chat fingerprint the user checked out of band. -/
abbrev Contacts := List (List UInt8 × KeyBlock)

/-- Pin a key under its own fingerprint. -/
def pin (k : KeyBlock) : List UInt8 × KeyBlock := (fingerprint k, k)

def Contacts.lookup (cs : Contacts) (f : List UInt8) : Option KeyBlock :=
  (cs.find? (·.1 == f)).map (·.2)

/-- The `(sender fingerprint, message id)` pairs of every accepted message. Never pruned (§2.3). -/
structure SeenSet where
  entries : List (List UInt8 × List UInt8) := []
  deriving Repr, DecidableEq, Inhabited

def SeenSet.contains (s : SeenSet) (f i : List UInt8) : Bool := s.entries.contains (f, i)

/-- Add an accepted message's sender and id. -/
def SeenSet.record (s : SeenSet) (e : ByteEnvelope) : SeenSet :=
  if s.contains e.fromFpr e.msgId then s else ⟨(e.fromFpr, e.msgId) :: s.entries⟩

theorem SeenSet.contains_record (s : SeenSet) (e : ByteEnvelope) : (s.record e).contains e.fromFpr e.msgId := by
  unfold record
  split
  · assumption
  · simp [contains]

/-- Recording keeps what was there. -/
theorem SeenSet.contains_of_record {s : SeenSet} {f i : List UInt8} (e : ByteEnvelope)
    (h : s.contains f i) : (s.record e).contains f i := by
  unfold record
  split
  · exact h
  · simp_all [contains]

def hexOf (l : List UInt8) : String := Hex.encode (Bytes.ofList l)

/-- `{"version": 1, "seen": [[sender fingerprint, message id], ...]}`, in hex. -/
def SeenSet.toJson (s : SeenSet) : Lean.Json :=
  Lean.Json.mkObj [("version", 1),
    ("seen", Lean.Json.arr (s.entries.map fun (f, i) => Lean.Json.arr #[hexOf f, hexOf i]).toArray)]

def SeenSet.fromJson? (j : Lean.Json) : Except String SeenSet := do
  let v ← j.getObjValAs? Nat "version"
  if v ≠ 1 then throw s!"unsupported seen-set version {v}"
  let items ← j.getObjValAs? (Array Lean.Json) "seen"
  let entries ← items.toList.mapM fun item => do
    let pair ← item.getArr?
    let #[f, i] := pair | throw "a seen-set entry must be [sender fingerprint, message id]"
    let some fb := Hex.decode (← f.getStr?) | throw "a seen-set fingerprint is not hex"
    let some ib := Hex.decode (← i.getStr?) | throw "a seen-set message id is not hex"
    pure (Bytes.toList fb, Bytes.toList ib)
  return ⟨entries⟩

def SeenSet.parse (text : String) : Except String SeenSet :=
  (Lean.Json.parse text).bind SeenSet.fromJson?

def SeenSet.render (s : SeenSet) : String := s.toJson.pretty

/-! ## Compose and receive -/

/-- Compose a chat message (binary) from `me` to `to`. -/
def compose (me : SecretKeyBlock) (to : KeyBlock) (id : List UInt8) (time : Nat)
    (rnd : EncryptionRandomness) (body : List UInt8) : Except String (List UInt8) :=
  Core.compose scheme me to id time rnd body

/-- Receive a chat message (binary): checks 1–6. -/
def receive (me : SecretKeyBlock) (contacts : Contacts) (seen : SeenSet) (w : List UInt8) :
    Except Rejection ByteEnvelope :=
  Core.receive scheme me contacts.lookup seen.contains w

/-- A fresh message id. -/
def freshId : IO (List UInt8) := do
  return Bytes.toList (← IO.getRandomBytes 16)

/-- Compose with a fresh id and randomness, at the current time. -/
def composeIO (me : SecretKeyBlock) (to : KeyBlock) (body : List UInt8) : IO (Except String (List UInt8)) := do
  return compose me to (← freshId) (← KeyGen.now) (← EncryptionRandomness.generate) body

/-! ## Proofs -/

theorem verifyChatMessage_eq_ok {key : PublicKey} {m : SignedMessage} :
    verifyChatMessage key m = .ok () ↔ verifyMessage key m = .ok () ∧ checkChatTag m.sig = .ok () := by
  unfold verifyChatMessage
  cases h : verifyMessage key m with
  | error => simp [bind, Except.bind]
  | ok u => cases u; simp [bind, Except.bind]

theorem decodeEnvelope_encodeEnvelope {e : ByteEnvelope} {p : List UInt8} (h : encodeEnvelope e = .ok p) :
    decodeEnvelope p = .ok e := by
  unfold encodeEnvelope at h
  split at h
  · rename_i hv
    cases h
    simp [decodeEnvelope, decode_encode e hv]
  · cases h

/-- The signed message `k.signMessage` makes, from the Ed25519 seed behind a consistent key. -/
theorem signMessage_of_consistent {k : SecretKey} (hk : k.consistent = true)
    (hm : k.pub.material matches .ed25519 _) {t : Nat} {data : List UInt8} {sm : SignedMessage}
    (hs : k.signMessage t data = .ok sm) :
    ∃ seed pk, Ed25519.publicKey seed = some pk ∧ k.pub.material = .ed25519 (Bytes.toList pk.val) ∧
      OpenPGP.signMessage seed k.pub t data = some sm := by
  unfold SecretKey.signMessage at hs
  unfold SecretKey.consistent at hk
  split at hs
  · rename_i q seed hmat hseed
    simp only [hmat, hseed, Option.any_eq_true, beq_iff_eq] at hk
    obtain ⟨pk, hpk, hq⟩ := hk
    split at hs
    · rename_i sm' hsm
      cases hs
      exact ⟨seed, pk, hpk, by rw [hmat, hq], hsm⟩
    · cases hs
  · cases hs
  · rename_i hmat; simp [hmat] at hm

/-- What lean-chat requires of a sender's key: its primary key is an Ed25519 key, and its secret
    matches it. -/
def SenderOk (a : SecretKeyBlock) : Prop :=
  a.primary.consistent = true ∧ (a.pub.primary.material matches .ed25519 _)

/-- What lean-chat requires of a recipient's key: one decryption subkey `k`, whose secret matches it,
    and which the public key offers for encryption. -/
def RecipientOk (b : SecretKeyBlock) (k : SecretKey) : Prop :=
  b.decryptionKeys = [k] ∧ k.consistent = true ∧ b.pub.encryptionKey = .ok k.pub ∧
    (k.pub.material matches .cv25519 ..)

/-- **The OpenPGP scheme is correct** (under the primitive contracts), for keys as lean-chat makes them. -/
theorem correct (h : Trust.Contracts.Primitives) {a b : SecretKeyBlock} {k : SecretKey}
    (ha : SenderOk a) (hb : RecipientOk b k) : scheme.Correct a b where
  decode_encode e p hp := decodeEnvelope_encodeEnvelope hp
  content_sign t p s hs := by
    obtain ⟨seed, _, _, _, hsm⟩ := signMessage_of_consistent ha.1 ha.2 hs
    show Except.ok s.literal.data = .ok p
    rw [signMessage_literal hsm]
  verify_sign t p s hs := by
    obtain ⟨seed, pk, hpk, hmat, hsm⟩ := signMessage_of_consistent ha.1 ha.2 hs
    exact (verifyChatMessage_eq_ok.mp (verifyChatMessage_signMessage h seed pk hpk _ hmat hsm)).1
  checkTag_sign t p s hs := by
    obtain ⟨seed, pk, hpk, hmat, hsm⟩ := signMessage_of_consistent ha.1 ha.2 hs
    exact (verifyChatMessage_eq_ok.mp (verifyChatMessage_signMessage h seed pk hpk _ hmat hsm)).2
  unseal_seal r s w hw := by
    obtain ⟨hkeys, hcons, henc, hcv⟩ := hb
    -- The scalar and point behind the consistent subkey.
    unfold SecretKey.consistent at hcons
    split at hcons
    · rename_i _ _ hmat _; simp [hmat] at hcv
    · rename_i R kh kc sc hmat hsc
      simp only [Option.any_eq_true, beq_iff_eq] at hcons
      obtain ⟨Rp, hR, hRv⟩ := hcons
      have hsec : k.secret = Bytes.toList sc.val := by
        rw [BytesN.val_of_ofBytes? hsc, Bytes.toList_ofList]
      have hmat' : k.pub.material = .cv25519 (Bytes.toList Rp.val) kh kc := by rw [hmat, hRv]
      change sealSigned b.pub r s = .ok w at hw
      unfold sealSigned at hw
      split at hw
      · cases hw
      · rename_i hsv
        rw [henc] at hw
        simp only at hw
        split at hw
        · cases hw
        · rename_i p body hep
          split at hw
          · rename_i hmv
            cases hw
            have hd := (decryptPackets_encryptParts h sc Rp hR k hsec hmat' r hep).2
            have hpk' : (⟨[p], body⟩ : Message).packets = [⟨1, p.serialize⟩, ⟨18, body⟩] := rfl
            show unsealBytes b _ = .ok s
            simp [unsealBytes, parseMessage_serialize _ hmv, openMessage, hkeys, hpk', hd,
              readSignedMessage_serialize s (Classical.not_not.mp hsv), bind, Except.bind]
          · cases hw
    · cases hcons

/-- **Honest runs work, over OpenPGP.** Under the primitive contracts, a recipient that has pinned the
    sender and not seen the id accepts what the sender composed, with exactly the envelope composed. -/
theorem receive_compose (h : Trust.Contracts.Primitives) {a b : SecretKeyBlock} {k : SecretKey}
    (ha : SenderOk a) (hb : RecipientOk b k) {id : List UInt8} {time : Nat} {rnd : EncryptionRandomness}
    {body w : List UInt8} (hw : compose a b.pub id time rnd body = .ok w) {contacts : Contacts}
    (hcon : contacts.lookup (fingerprint a.pub) = some a.pub) {seen : SeenSet}
    (hseen : seen.contains (fingerprint a.pub) id = false) :
    receive b contacts seen w = .ok ⟨fingerprint a.pub, fingerprint b.pub, id, time, body⟩ :=
  Core.receive_compose (correct h ha hb) hw hcon hseen

end LeanChat.Protocol.Concrete
