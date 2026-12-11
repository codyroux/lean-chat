import LeanChat.Security.Execution

/-!
# Reading messages as terms (`docs/PLAN.md` §10.3, Stage 37)

`DolevYaoSound` (`Security.Simulation`; an assumption until Stage 39) says that every run of the
concrete code has a symbolic counterpart. Stages 37–40 prove the part of that which is functional correctness, the **simulation
of honest steps**, and leave only a statement about the attacker as an assumption. This module is
the first step: one message, in both directions.

**Reading** (D14). The simulator reads a message as a term the way the recipient's client reads it:
it decrypts the message with the recipient's key, reads the signed message inside and the envelope
it signs, and builds

```
sealed B k (sign A ⦃tag, encodeEnv e⦄)   (= ⦃crypt (pubEK B) (key (sess k)), crypt (sess k) (sign A ⦃tag, …⦄)⦄)
```

where `B` is the recipient, `k` the index of the session key that opened the message, `A` the sender
the envelope names, `tag` is `chat` exactly when the signature carries the lean-chat tag in its
hashed area, and `e` is the envelope with its fingerprints read as agents and its id and body read as
indices. Fingerprints are agents through a bijective numbering (`agentOf`, `fprOf`). The indices
come from a `Reading`. Stage 38 builds one from a run: an envelope an honest user composed gets the
indices of that send (D15).

The term says that the signature is the sender's. That is what checks 2 and 4 establish when the
message is accepted, and accepted messages are the only ones the simulation reads.

Proved, with no assumption beyond the primitive contracts:
* `compose_read`: for keys as lean-chat makes them (`SenderOk`, `RecipientOk`), reading what
  `Concrete.compose` produced gives exactly what `Core.compose Symbolic` produces, for the read agents
  and indices. Honest sending simulates.
* `receive_read`: if `Concrete.receive` accepts a message with envelope `e`, the message reads as a
  term that `Core.receive Symbolic` accepts with the read envelope of `e`, for any symbolic contacts
  and counters that agree with the concrete ones. Honest receiving simulates.

What is left for the attacker is whether the term a message reads as could have been built from what
the attacker knows: the assumption `NoForgery`, about the messages accepted in one run (Stage 53;
Stages 39–52 stated it of every run, which was false).
-/

namespace LeanChat.Security

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-! ## Fingerprints as agents -/

/-- Byte strings as numbers, in bijective base-256 numeration: `[]` is 0, and `b :: l` is
    `b + 1 + 256 · l`. -/
def fprCode : List UInt8 → Nat
  | [] => 0
  | b :: l => b.toNat + 1 + 256 * fprCode l

/-- The inverse of `fprCode`. -/
def fprDecode (n : Nat) : List UInt8 :=
  if n = 0 then [] else UInt8.ofNat ((n - 1) % 256) :: fprDecode ((n - 1) / 256)
termination_by n
decreasing_by omega

theorem fprDecode_fprCode (l : List UInt8) : fprDecode (fprCode l) = l := by
  induction l with
  | nil => rw [fprCode, fprDecode]; rfl
  | cons b l ih =>
    rw [fprCode, fprDecode]
    have hb := UInt8.toNat_lt b
    have h1 : b.toNat + 1 + 256 * fprCode l ≠ 0 := by omega
    have h2 : (b.toNat + 1 + 256 * fprCode l - 1) % 256 = b.toNat := by omega
    have h3 : (b.toNat + 1 + 256 * fprCode l - 1) / 256 = fprCode l := by omega
    simp only [h1, ↓reduceIte, h2, h3, ih, UInt8.ofNat_toNat]

/-- The agent of the model that a fingerprint stands for. -/
def agentOf (f : Fpr) : Model.Agent := .user (fprCode f)

/-- The fingerprint an agent of the model stands for. The attacker's agent `spy` stands for no key. -/
def fprOf : Model.Agent → Fpr
  | .user n => fprDecode n
  | .spy => []

@[simp] theorem fprOf_agentOf (f : Fpr) : fprOf (agentOf f) = f := fprDecode_fprCode f

theorem agentOf_injective {f g : Fpr} (h : agentOf f = agentOf g) : f = g := by
  rw [← fprOf_agentOf f, h, fprOf_agentOf]

@[simp] theorem agentOf_inj {f g : Fpr} : agentOf f = agentOf g ↔ f = g :=
  ⟨agentOf_injective, congrArg agentOf⟩

/-! ## Reading a message -/

/-- How the simulator names the unguessable values of a message: the nonce standing for an
    envelope's id, the text standing for its body, and the session key standing for the bytes of a
    session key that opened that envelope. (The envelope is an argument of `sess` so that a session
    key is an honest send's only together with that send's envelope, Stage 40.) -/
structure Reading where
  nonce : ByteEnvelope → Nat
  text : ByteEnvelope → Nat
  sess : List UInt8 → ByteEnvelope → Nat

/-- An envelope, read: its fingerprints as agents, its id and body as indices, its number and time
    as they are. -/
def Reading.env (ρ : Reading) (e : ByteEnvelope) : Model.Sym.Env :=
  ⟨agentOf e.fromFpr, agentOf e.toFpr, ρ.nonce e, e.seq, e.timestamp, ρ.text e⟩

/-- A signature's context, read: `chat` if the lean-chat tag is in its hashed area. -/
def readTag (sig : Signature) : Model.Tag := if sig.hasChatTag then .chat else .other 0

/-- The term message `w` reads as, for the holder of `me`: the message decrypted, and the signed
    envelope inside read as a term (see the module documentation). An error if it does not decrypt
    or the signed data is not an envelope. -/
def readWire (ρ : Reading) (me : SecretKeyBlock) (w : List UInt8) : Except String Model.Msg := do
  let (key, sm) ← unsealParts me w
  let e ← decodeEnvelope sm.literal.data
  return Model.Sym.sealed (agentOf (fingerprint me.pub)) (ρ.sess key e)
    (.sign (agentOf e.fromFpr) ⦃.tag (readTag sm.sig), Model.Sym.encodeEnv (ρ.env e)⦄)

theorem readWire_eq (ρ : Reading) {me : SecretKeyBlock} {w key : List UInt8} {sm : SignedMessage}
    {e : ByteEnvelope} (hu : unsealParts me w = .ok (key, sm))
    (hd : decodeEnvelope sm.literal.data = .ok e) :
    readWire ρ me w = .ok (Model.Sym.sealed (agentOf (fingerprint me.pub)) (ρ.sess key e)
      (.sign (agentOf e.fromFpr) ⦃.tag (readTag sm.sig), Model.Sym.encodeEnv (ρ.env e)⦄)) := by
  simp only [readWire, hu, hd, bind, Except.bind, pure, Except.pure]

theorem readTag_of_checkChatTag {sig : Signature} (h : checkChatTag sig = .ok ()) :
    readTag sig = .chat := by
  unfold checkChatTag at h
  unfold readTag
  split at h
  · cases h
  · split at h
    · rename_i ht; simp [ht]
    · split at h <;> cases h

/-! ## Honest steps simulate -/

/-- **Honest sending simulates.** Under the primitive contracts, for keys as lean-chat makes them,
    reading what `Concrete.compose` produced, with the recipient's key, gives exactly what
    `Core.compose Symbolic` produces for the agents of the two keys, the indices of the envelope, and
    the index of the session key. -/
theorem compose_read (h : Trust.Contracts.Primitives) {a b : SecretKeyBlock} {k : SecretKey}
    (ha : SenderOk a) (hb : RecipientOk b k) {id : List UInt8} {seq time : Nat}
    {rnd : EncryptionRandomness} {body w : List UInt8}
    (hw : Concrete.compose a b.pub id seq time rnd body = .ok w) (ρ : Reading) :
    readWire ρ b w =
      Core.compose Model.Symbolic (agentOf (fingerprint a.pub)) (agentOf (fingerprint b.pub))
        (ρ.nonce ⟨fingerprint a.pub, fingerprint b.pub, id, seq, time, body⟩) seq time
        (ρ.sess (Bytes.toList rnd.sessionKey.val) ⟨fingerprint a.pub, fingerprint b.pub, id, seq, time, body⟩)
        (ρ.text ⟨fingerprint a.pub, fingerprint b.pub, id, seq, time, body⟩) := by
  have hc := correct h ha hb
  unfold Concrete.compose Core.compose at hw
  cases hp : scheme.encode (Core.envelope scheme a b.pub id seq time body) with
  | error d => simp [hp, bind, Except.bind] at hw
  | ok p =>
    cases hs : scheme.sign a time p with
    | error d => simp [hp, hs, bind, Except.bind] at hw
    | ok s =>
      simp only [hp, hs, bind, Except.bind] at hw
      have hd : decodeEnvelope p = .ok ⟨fingerprint a.pub, fingerprint b.pub, id, seq, time, body⟩ :=
        hc.decode_encode _ _ hp
      have hcont : (Except.ok s.literal.data : Except String _) = .ok p := hc.content_sign _ _ _ hs
      cases hcont
      have htag : readTag s.sig = .chat := readTag_of_checkChatTag (hc.checkTag_sign _ _ _ hs)
      have hu := unsealParts_sealSigned h hb hw
      rw [readWire_eq ρ hu hd, htag, Model.Sym.compose_eq]
      rfl

/-- The recipient of an honest message opens it with the session key the sender chose. -/
theorem compose_unsealParts (h : Trust.Contracts.Primitives) {a b : SecretKeyBlock} {k : SecretKey}
    (hb : RecipientOk b k) {id : List UInt8} {seq time : Nat} {rnd : EncryptionRandomness}
    {body w : List UInt8} (hw : Concrete.compose a b.pub id seq time rnd body = .ok w) :
    ∃ s, unsealParts b w = .ok (Bytes.toList rnd.sessionKey.val, s) := by
  unfold Concrete.compose Core.compose at hw
  cases hp : scheme.encode (Core.envelope scheme a b.pub id seq time body) with
  | error d => simp [hp, bind, Except.bind] at hw
  | ok p =>
    cases hs : scheme.sign a time p with
    | error d => simp [hp, hs, bind, Except.bind] at hw
    | ok s =>
      simp only [hp, hs, bind, Except.bind] at hw
      exact ⟨s, unsealParts_sealSigned h hb hw⟩

/-- **What an accepted message reads as**: the chat signature, by the sender its envelope names, on
    the read envelope, sealed to the receiver with the session key that opened it. -/
theorem receive_readWire {me : SecretKeyBlock} {cs : Contacts} {now : Nat} {next : Fpr → Nat}
    {w : List UInt8} {e : ByteEnvelope} (h : Concrete.receive me cs now next w = .ok e) (ρ : Reading) :
    ∃ key, readWire ρ me w = .ok (Model.Sym.sealed (agentOf (fingerprint me.pub)) (ρ.sess key e)
      (Model.Sym.chatSig (agentOf e.fromFpr) (Model.Sym.encodeEnv (ρ.env e)))) := by
  obtain ⟨ha, _, _⟩ := Core.receive_eq_ok_iff_authenticate.mp h
  obtain ⟨s, _, hs, hd, _, _, ht, _, _⟩ := Core.authenticate_eq_ok.mp ha
  -- The session key that opened it.
  have hs' : unsealBytes me w = .ok s := hs
  rw [unsealBytes_eq] at hs'
  obtain ⟨key, hu⟩ : ∃ key, unsealParts me w = .ok (key, s) := by
    cases hu : unsealParts me w with
    | error => rw [hu] at hs'; cases hs'
    | ok r =>
      obtain ⟨key, s'⟩ := r
      rw [hu] at hs'
      cases hs'
      exact ⟨key, rfl⟩
  have hd' : decodeEnvelope s.literal.data = .ok e := hd
  have htag : readTag s.sig = .chat := readTag_of_checkChatTag ht
  refine ⟨key, ?_⟩
  rw [readWire_eq ρ hu hd', htag]
  rfl

/-- **Honest receiving simulates.** If `Concrete.receive` accepts `w` with envelope `e`, then `w`
    reads as a term that `Core.receive Symbolic` accepts, with the read envelope of `e`, at the same
    clock reading, for any symbolic contacts that pin the agent of every pinned fingerprint and any
    symbolic counters that agree with the concrete ones. -/
theorem receive_read {me : SecretKeyBlock} {cs : Contacts} {now : Nat} {next : Fpr → Nat}
    {w : List UInt8} {e : ByteEnvelope} (h : Concrete.receive me cs now next w = .ok e) (ρ : Reading)
    {contacts : Model.Agent → Option Model.Agent}
    (hc : ∀ f, (cs.lookup f).isSome → contacts (agentOf f) = some (agentOf f))
    {next' : Model.Agent → Nat} (hn : ∀ f, next' (agentOf f) = next f) :
    ∃ X, readWire ρ me w = .ok X ∧
      Core.receive Model.Symbolic (agentOf (fingerprint me.pub)) contacts (window now) next' X =
        .ok (ρ.env e) := by
  obtain ⟨ha, hclock, hseq⟩ := Core.receive_eq_ok_iff_authenticate.mp h
  obtain ⟨_, c, _, _, hcon, _, _, _, h5⟩ := Core.authenticate_eq_ok.mp ha
  obtain ⟨key, hr⟩ := receive_readWire h ρ
  refine ⟨_, hr, ?_⟩
  refine Model.Sym.receive_eq_ok.mpr ⟨⟨ρ.sess key e, rfl⟩, ?_, ?_, hclock, ?_⟩
  · show agentOf e.toFpr = agentOf (fingerprint me.pub)
    rw [h5]; rfl
  · exact hc _ (by rw [show cs.lookup e.fromFpr = some c from hcon]; rfl)
  · show e.seq = next' (agentOf e.fromFpr)
    rw [hn]; exact hseq

/-- An accepted envelope is addressed to the receiver (check 5). -/
theorem receive_toFpr {me : SecretKeyBlock} {cs : Contacts} {now : Nat} {next : Fpr → Nat}
    {w : List UInt8} {e : ByteEnvelope} (h : Concrete.receive me cs now next w = .ok e) :
    e.toFpr = fingerprint me.pub := by
  obtain ⟨ha, _, _⟩ := Core.receive_eq_ok_iff_authenticate.mp h
  obtain ⟨_, _, _, _, _, _, _, _, h5⟩ := Core.authenticate_eq_ok.mp ha
  exact h5

end LeanChat.Security
