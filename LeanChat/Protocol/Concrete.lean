import Lean.Data.Json
import LeanChat.OpenPGP.Message
import LeanChat.OpenPGP.KeyGen
import LeanChat.Protocol.Core
import LeanChat.Crypto.Random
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
number expected next from each sender (`Counters`, D9; a sender keeps the same structure for the
numbers it uses). Counters have a JSON form, for the client store. `authenticate` is checks 1–5 alone.

Proved:
* `correct`: under the primitive contracts, `scheme` is `Scheme.Correct` for keys as lean-chat makes them
  (a consistent Ed25519 primary key; one consistent ECDH subkey, the one the public key offers for
  encryption). With `Core.receive_compose`: `receive_compose`, the recipient accepts what the sender
  composed.
* `unsealParts_sealSigned`: the recipient unseals what was sealed to it, with the session key it
  was sealed under (Stage 37; `unsealParts` is `unsealBytes` with that key, `unsealBytes_eq`).
* `Counters.get_set`: what setting a counter does.
* `compose_bytes` (Stage 54): what `compose` puts on the network is one PKESK for the recipient
  key's encryption subkey, then the SEIPD encryption, under the session key it wraps, of the signed
  envelope. The plaintext occurs in the bytes only inside that encryption.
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

/-- `unsealBytes`, also returning the session key that opened the message (Stage 37: the security
    proof reads it, `Security.Reading`). -/
def unsealParts (me : SecretKeyBlock) (w : List UInt8) :
    Except String (List UInt8 × SignedMessage) := do
  let m ← parseMessage w
  let (key, plain) ← decryptWithKey me.decryptionKeys m.packets
  match readSignedMessage plain with
  | .ok sm => .ok (key, sm)
  | .error e => .error s!"inside the encrypted data: {e}"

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

/-! ## Contacts and the counters -/

/-- Contacts: each key pinned under the lean-chat fingerprint the user checked out of band. -/
abbrev Contacts := List (List UInt8 × KeyBlock)

/-- Pin a key under its own fingerprint. -/
def pin (k : KeyBlock) : List UInt8 × KeyBlock := (fingerprint k, k)

def Contacts.lookup (cs : Contacts) (f : List UInt8) : Option KeyBlock :=
  (cs.find? (·.1 == f)).map (·.2)

/-- A sequence number per fingerprint (D8, D9): for a receiver, the next number it expects from
    each sender; for a sender, the next number it uses for each recipient. Absent means 0. -/
structure Counters where
  entries : List (List UInt8 × Nat) := []
  deriving Repr, DecidableEq, Inhabited

def Counters.get (c : Counters) (f : List UInt8) : Nat :=
  ((c.entries.find? (·.1 == f)).map (·.2)).getD 0

/-- Set the number for `f`. -/
def Counters.set (c : Counters) (f : List UInt8) (n : Nat) : Counters :=
  ⟨(f, n) :: c.entries.filter (·.1 != f)⟩

@[simp] theorem Counters.get_set_self (c : Counters) (f : List UInt8) (n : Nat) : (c.set f n).get f = n := by
  simp [get, set]

theorem Counters.get_set_ne (c : Counters) {f g : List UInt8} (n : Nat) (h : g ≠ f) :
    (c.set f n).get g = c.get g := by
  have hfg : (f == g) = false := by simpa using Ne.symm h
  simp only [get, set, List.find?_cons, hfg]
  congr 2
  induction c.entries with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x.1 = f <;> by_cases hg : x.1 = g <;> simp_all

theorem Counters.get_set (c : Counters) (f g : List UInt8) (n : Nat) :
    (c.set f n).get g = if g = f then n else c.get g := by
  split
  · subst_vars; simp
  · exact c.get_set_ne n ‹_›

def hexOf (l : List UInt8) : String := Hex.encode (Bytes.ofList l)

/-- `[[fingerprint, number], ...]`, fingerprints in hex. -/
def Counters.toJson (c : Counters) : Lean.Json :=
  Lean.Json.arr ((c.entries.map fun (f, n) => Lean.Json.arr #[hexOf f, n]).toArray)

def Counters.fromJson? (j : Lean.Json) : Except String Counters := do
  let items ← j.getArr?
  let entries ← items.toList.mapM fun item => do
    let pair ← item.getArr?
    let #[f, n] := pair | throw "a counter must be [fingerprint, number]"
    let some fb := Hex.decode (← f.getStr?) | throw "a counter's fingerprint is not hex"
    pure (Bytes.toList fb, ← n.getNat?)
  return ⟨entries⟩

/-! ## Compose and receive -/

/-- Compose a chat message (binary) from `me` to `to`, with sequence number `seq`. -/
def compose (me : SecretKeyBlock) (to : KeyBlock) (id : List UInt8) (seq : Nat) (time : Nat)
    (rnd : EncryptionRandomness) (body : List UInt8) : Except String (List UInt8) :=
  Core.compose scheme me to id seq time rnd body

/-- Checks 1–5 of a chat message (binary): who sent it, and what it says. -/
def authenticate (me : SecretKeyBlock) (contacts : Contacts) (w : List UInt8) :
    Except Rejection ByteEnvelope :=
  Core.authenticate scheme me contacts.lookup w

/-- Receive a chat message (binary) at clock reading `now`: checks 1–7, `next` giving the number
    expected from each sender. -/
def receive (me : SecretKeyBlock) (contacts : Contacts) (now : Nat) (next : List UInt8 → Nat)
    (w : List UInt8) : Except Rejection ByteEnvelope :=
  Core.receive scheme me contacts.lookup (window now) next w

/-- A fresh message id. -/
def freshId : IO (List UInt8) := do
  return Bytes.toList (← Crypto.Random.bytes 16)

/-- Compose with a fresh id and randomness, at the current time. -/
def composeIO (me : SecretKeyBlock) (to : KeyBlock) (seq : Nat) (body : List UInt8) :
    IO (Except String (List UInt8)) := do
  return compose me to (← freshId) seq (← KeyGen.now) (← EncryptionRandomness.generate) body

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

/-- `unsealBytes` is the signed message of `unsealParts`. -/
theorem unsealBytes_eq (me : SecretKeyBlock) (w : List UInt8) :
    unsealBytes me w = (unsealParts me w).map Prod.snd := by
  unfold unsealBytes unsealParts openMessage
  cases parseMessage w with
  | error => rfl
  | ok m =>
    simp only [Except.bind, bind, decryptPackets_eq]
    cases decryptWithKey me.decryptionKeys m.packets with
    | error => rfl
    | ok r =>
      obtain ⟨key, plain⟩ := r
      simp only [Except.map]
      cases readSignedMessage plain <;> rfl

/-- **What `receive` accepts was signed binary and encrypted with AES-256** (Stage 48, red-team
    F7b, F7c): its signature has type 0x00, and the session key that opened it came, for AES-256,
    from a PKESK addressed to one of the receiver's keys. -/
theorem receive_binary_aes256 {me : SecretKeyBlock} {cs : Contacts} {now : Nat} {next : List UInt8 → Nat}
    {w : List UInt8} {e : ByteEnvelope} (h : receive me cs now next w = .ok e) :
    ∃ sm, unsealBytes me w = .ok sm ∧ sm.sig.sigType = 0x00 ∧
      ∃ m pkesks body key, parseMessage w = .ok m ∧ splitEncrypted m.packets = .ok (pkesks, body) ∧
        findSessionKey me.decryptionKeys pkesks = .ok (sessionCipher, key) := by
  obtain ⟨s, c, hu, -, -, -, ht, -⟩ := (Core.receive_eq_ok (S := scheme)).mp h
  refine ⟨s, hu, checkChatTag_binary ht, ?_⟩
  have hu' : unsealBytes me w = .ok s := hu
  rw [unsealBytes_eq] at hu'
  unfold unsealParts at hu'
  cases hm : parseMessage w with
  | error => simp [hm, bind, Except.bind, Except.map] at hu'
  | ok m =>
    cases hd : decryptWithKey me.decryptionKeys m.packets with
    | error => simp [hm, hd, bind, Except.bind, Except.map] at hu'
    | ok r =>
      obtain ⟨key, plain⟩ := r
      obtain ⟨pk, body, hs, hf⟩ := decryptWithKey_aes256 hd
      exact ⟨m, pk, body, key, rfl, hs, hf⟩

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

/-- **The recipient unseals what was sealed to it, with its session key.** -/
theorem unsealParts_sealSigned (h : Trust.Contracts.Primitives) {b : SecretKeyBlock} {k : SecretKey}
    (hb : RecipientOk b k) {r : EncryptionRandomness} {s : SignedMessage} {w : List UInt8}
    (hw : sealSigned b.pub r s = .ok w) :
    unsealParts b w = .ok (Bytes.toList r.sessionKey.val, s) := by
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
          have hd := (decryptWithKey_encryptParts h sc Rp hR k hsec hmat' r hep).2
          have hpk' : (⟨[p], body⟩ : Message).packets = [⟨1, p.serialize⟩, ⟨18, body⟩] := rfl
          simp [unsealParts, parseMessage_serialize _ hmv, hkeys, hpk', hd,
            readSignedMessage_serialize s (Classical.not_not.mp hsv), bind, Except.bind]
        · cases hw
  · cases hcons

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
    have hu : unsealParts b w = .ok (Bytes.toList r.sessionKey.val, s) :=
      unsealParts_sealSigned h hb hw
    exact (unsealBytes_eq b w).trans (by rw [hu]; rfl)

/-- What `encryptParts` makes: the PKESK wrapping the session key for `r`, and the SEIPD encryption
    of `plain` under that session key. -/
theorem encryptParts_some {r : PublicKey} {rnd : EncryptionRandomness} {plain : List UInt8}
    {pk : Pkesk} {ct : List UInt8} (h : encryptParts r rnd plain = some (pk, ct)) :
    encryptSessionKey r rnd.ephemeral sessionCipher (Bytes.toList rnd.sessionKey.val) = some pk ∧
      ∃ k, Aes.Key.ofBytes? rnd.sessionKey.val = some k ∧ Seipd.encrypt k rnd.prefixBlock plain = some ct := by
  unfold encryptParts at h
  cases hp : encryptSessionKey r rnd.ephemeral sessionCipher (Bytes.toList rnd.sessionKey.val) with
  | none => simp [hp] at h
  | some p =>
    simp only [hp, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · cases h
    · cases hk : Aes.Key.ofBytes? rnd.sessionKey.val with
      | none => simp [hk] at h
      | some k =>
        cases hs : Seipd.encrypt k rnd.prefixBlock plain with
        | none => simp [hk, hs] at h
        | some c =>
          simp only [hk, hs, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, k, rfl, hs⟩

/-- **What `compose` puts on the network** (Stage 54, red-team round 2, S2): the message is one
    PKESK made for the recipient key's encryption subkey `sub`, then the SEIPD encryption of the
    signed envelope under the session key that PKESK wraps (`encryptParts_some`). The plaintext
    occurs in the bytes only inside that encryption, and the session key only wrapped for `sub`. -/
theorem compose_bytes {me : SecretKeyBlock} {to : KeyBlock} {id : List UInt8} {seq time : Nat}
    {rnd : EncryptionRandomness} {body x : List UInt8} (hx : compose me to id seq time rnd body = .ok x) :
    ∃ (p : List UInt8) (sm : SignedMessage) (sub : PublicKey) (pk : Pkesk) (ct : List UInt8),
      encodeEnvelope (Core.envelope scheme me to id seq time body) = .ok p ∧
      me.primary.signMessage time p = .ok sm ∧ to.encryptionKey = .ok sub ∧
      encryptParts sub rnd sm.serialize = some (pk, ct) ∧ x = (⟨[pk], ct⟩ : Message).serialize := by
  change (do
    let p ← encodeEnvelope (Core.envelope scheme me to id seq time body)
    let s ← me.primary.signMessage time p
    sealSigned to rnd s : Except String (List UInt8)) = .ok x at hx
  cases hp : encodeEnvelope (Core.envelope scheme me to id seq time body) with
  | error e => rw [hp] at hx; cases hx
  | ok p =>
    rw [hp] at hx
    cases hs : me.primary.signMessage time p with
    | error e => simp only [hs, bind, Except.bind] at hx; cases hx
    | ok sm =>
      have hx' : sealSigned to rnd sm = .ok x := by
        simpa only [hs, bind, Except.bind] using hx
      unfold sealSigned at hx'
      split at hx'
      · cases hx'
      · split at hx'
        · cases hx'
        · rename_i sub hsub
          split at hx'
          · cases hx'
          · rename_i pk ct hep
            dsimp only at hx'
            split at hx'
            · cases hx'
              exact ⟨p, sm, sub, pk, ct, rfl, hs, hsub, hep, rfl⟩
            · cases hx'

/-- **Honest runs work, over OpenPGP.** Under the primitive contracts, a recipient that has pinned the
    sender and expects the sequence number accepts what the sender composed, with exactly the envelope
    composed. -/
theorem receive_compose (h : Trust.Contracts.Primitives) {a b : SecretKeyBlock} {k : SecretKey}
    (ha : SenderOk a) (hb : RecipientOk b k) {id : List UInt8} {seq time : Nat}
    {rnd : EncryptionRandomness} {body w : List UInt8} (hw : compose a b.pub id seq time rnd body = .ok w)
    {contacts : Contacts} (hcon : contacts.lookup (fingerprint a.pub) = some a.pub)
    {now : Nat} (hnow : now ≤ time + maxAge ∧ time ≤ now + maxSkew)
    {next : List UInt8 → Nat} (hnext : next (fingerprint a.pub) = seq) :
    receive b contacts now next w = .ok ⟨fingerprint a.pub, fingerprint b.pub, id, seq, time, body⟩ :=
  Core.receive_compose (correct h ha hb) hw hcon (window_eq_timely.mpr hnow) hnext

end LeanChat.Protocol.Concrete
