import LeanChat.Model.Trace

/-!
# Why checks 3, 5 and 6 are there (Stages 25 and 29)

Three attacks, each an explicit trace under the rules of `Model.Run`, against a copy of
`Core.receive` with one check removed. Each shows that the check is needed, and that the model is
strong enough to find the attack. The real `Core.receive` rejects the attack message, with the
reason of the missing check.

* **Forwarding** (without check 5, `to = me`): Alice writes to Bob, who is compromised. Bob opens the
  message and seals Alice's signed content to Carol, with the same session key. Carol accepts a
  message from Alice that Alice never sent her.
* **Cross-context replay** (without check 3, the chat tag): the attacker invents an id and a body,
  and has Alice sign the envelope outside chat (the `oracle` rule: a signature with another tag).
  It seals that signature to Bob, who accepts a message Alice never sent.
* **Replay** (without check 6, the sequence number; Stages 29 and 31): the attacker sends Bob
  Alice's message again, and Bob delivers it twice.

The first two break `authenticity` (`Model.Authenticity`), the third `no_replay`.
-/

namespace LeanChat.Model.Attacks

open Set Protocol Sym


/-! ## The weakened receivers -/

/-- `Core.receive` without check 5 (the envelope is addressed to us). -/
def receiveNoCheck5 (S : Scheme) (me : S.SecKey) (contacts : S.Fpr → Option S.PubKey)
    (clock : S.Time → Timeliness) (next : S.Fpr → Nat) (w : S.Wire) : Except Rejection S.Env :=
  match S.unsealWith me w with
  | .error d => .error (.undecryptable d)
  | .ok s =>
    match S.content s >>= S.decode with
    | .error d => .error (.malformed d)
    | .ok e =>
      match contacts e.fromFpr with
      | none => .error .unknownSender
      | some c =>
        match S.verify c s with
        | .error d => .error (.badSignature d)
        | .ok () =>
          match S.checkTag s with
          | .error d => .error (.notForChat d)
          | .ok () =>
            if S.fingerprint c ≠ e.fromFpr then .error .senderMismatch
            else
              match Core.onTime S clock e with
              | .error r => .error r
              | .ok e => Core.inOrder S next e

/-- `Core.receive` without check 3 (the signature carries the chat tag). -/
def receiveNoCheck3 (S : Scheme) (me : S.SecKey) (contacts : S.Fpr → Option S.PubKey)
    (clock : S.Time → Timeliness) (next : S.Fpr → Nat) (w : S.Wire) : Except Rejection S.Env :=
  match S.unsealWith me w with
  | .error d => .error (.undecryptable d)
  | .ok s =>
    match S.content s >>= S.decode with
    | .error d => .error (.malformed d)
    | .ok e =>
      match contacts e.fromFpr with
      | none => .error .unknownSender
      | some c =>
        match S.verify c s with
        | .error d => .error (.badSignature d)
        | .ok () =>
          if S.fingerprint c ≠ e.fromFpr then .error .senderMismatch
          else if e.toFpr ≠ S.fingerprint (S.pubOf me) then .error .notForUs
          else
            match Core.onTime S clock e with
            | .error r => .error r
            | .ok e => Core.inOrder S next e

abbrev alice : Agent := .user 1
abbrev bob : Agent := .user 2
abbrev carol : Agent := .user 3

/-! ## Forwarding -/

/-- Bob is compromised. -/
def fwdBad : Set Agent := {.spy, bob}

/-- Alice's envelope to Bob: id 1, her first message to him (number 0), time 0, body 1. -/
def fwdEnv : Env := ⟨alice, bob, 1, 0, 0, 1⟩

/-- Alice's signed content, re-sealed to Carol under the same session key. -/
def fwdMsg : Msg := sealed carol 1 (chatSig alice (encodeEnv fwdEnv))

def fwdTrace : List Event :=
  [.delivered carol alice 1 0 0 1 0,
   .says alice bob (sealed bob 1 (chatSig alice (encodeEnv fwdEnv))),
   .sent alice bob 1 0 0 1]

/-- **Without check 5, forwarding works**: Carol accepts a message from Alice, though Alice and
    Carol are honest and Alice never sent anything to Carol. -/
theorem forwarding_attack :
    Run (receiveNoCheck5 Symbolic) fwdBad fwdTrace ∧ alice ∉ fwdBad ∧ carol ∉ fwdBad ∧
      Event.delivered carol alice 1 0 0 1 0 ∈ fwdTrace ∧
      ∀ n q time t, Event.sent alice carol n q time t ∉ fwdTrace := by
  have hA : alice ∉ fwdBad := by rintro (h | h) <;> cases h
  have hC : carol ∉ fwdBad := by rintro (h | h) <;> cases h
  have h1 := Run.send (rcv := receiveNoCheck5 Symbolic) Run.nil hA
    (by rintro ⟨_, h, _⟩; cases h) (by rintro ⟨_, h, hl⟩; cases h; exact hl)
    (by rintro ⟨_, h, _⟩; cases h) (compose_eq alice bob 1 0 0 1 1)
  -- The attacker opens the session key with Bob's private key, then the signed content.
  have hk : Msg.key (.sess 1) ∈ analz (spies fwdBad [.says alice bob (sealed bob 1
      (chatSig alice (encodeEnv fwdEnv))), .sent alice bob 1 0 0 1]) :=
    analz.decrypt (analz.fst (analz.inj (mem_insert _ _)))
      (analz.inj (Or.inr (Or.inr (Or.inr ⟨bob, Or.inr rfl, Or.inl rfl⟩))))
  have hs := analz.decrypt (analz.snd (analz.inj (mem_insert _ _))) hk
  have hX : fwdMsg ∈ synth (analz (spies fwdBad [.says alice bob (sealed bob 1
      (chatSig alice (encodeEnv fwdEnv))), .sent alice bob 1 0 0 1])) :=
    synth.mpair (synth.crypt (synth.inj hk) (analz.inj (Or.inr (Or.inl ⟨carol, rfl⟩))))
      (synth.crypt (synth.inj hs) hk)
  refine ⟨Run.recv (contacts := some) (now := 0) (e := fwdEnv) h1 hC hX rfl, hA, hC, List.mem_cons_self .., ?_⟩
  intro n q time t h
  simp [fwdTrace] at h

/-- The real `Core.receive` refuses the forwarded message at check 5. -/
example : Core.receive Symbolic carol some (window 0) (fun _ => 0) fwdMsg = .error .notForUs := rfl

/-! ## Cross-context replay -/

/-- Only the attacker is compromised. -/
def ccBad : Set Agent := {.spy}

/-- The envelope the attacker makes up: from Alice to Bob, its own id 7 and body 9, number 0. -/
def ccEnv : Env := ⟨alice, bob, 7, 0, 0, 9⟩

/-- Alice's signature on it, made outside chat (tag `other 0`). -/
def ccSig : Msg := .sign alice ⦃.tag (.other 0), encodeEnv ccEnv⦄

def ccMsg : Msg := sealed bob 5 ccSig

def ccTrace : List Event :=
  [.delivered bob alice 7 0 0 9 0,
   .says alice .spy ccSig,
   .gen (.key (.sess 5)), .gen (.text 9), .gen (.nonce 7)]

/-- **Without check 3, a signature made for another purpose is accepted as a chat message**: Bob
    accepts a message from Alice, though both are honest and Alice never sent one. -/
theorem cross_context_attack :
    Run (receiveNoCheck3 Symbolic) ccBad ccTrace ∧ alice ∉ ccBad ∧ bob ∉ ccBad ∧
      Event.delivered bob alice 7 0 0 9 0 ∈ ccTrace ∧
      ∀ b n q time t, Event.sent alice b n q time t ∉ ccTrace := by
  have hA : alice ∉ ccBad := fun h => by cases h
  have hB : bob ∉ ccBad := fun h => by cases h
  have h1 := Run.gen (rcv := receiveNoCheck3 Symbolic) (bad := ccBad) Run.nil
    (x := .nonce 7) trivial (by rintro ⟨_, h, _⟩; cases h)
  have h2 := Run.gen h1 (x := .text 9) trivial (by simp)
  have h3 := Run.gen h2 (x := .key (.sess 5)) trivial (by simp)
  -- The attacker builds the envelope from its own id and body, and Alice signs it outside chat.
  have he : encodeEnv ccEnv ∈ synth (analz (spies ccBad [.gen (.key (.sess 5)), .gen (.text 9),
      .gen (.nonce 7)])) :=
    synth.mpair (synth.agent _) (synth.mpair (synth.agent _)
      (synth.mpair (synth.inj (analz.inj (Or.inr (Or.inr (Or.inl rfl)))))
        (synth.mpair (synth.number _)
          (synth.mpair (synth.number _) (synth.inj (analz.inj (Or.inr (Or.inl rfl))))))))
  have h4 := Run.oracle (j := 0) h3 hA he
  -- It seals the signature to Bob under its own session key.
  have hk : Msg.key (.sess 5) ∈ analz (spies ccBad [.says alice .spy ccSig, .gen (.key (.sess 5)),
      .gen (.text 9), .gen (.nonce 7)]) := analz.inj (Or.inr (Or.inl rfl))
  have hX : ccMsg ∈ synth (analz (spies ccBad [.says alice .spy ccSig, .gen (.key (.sess 5)),
      .gen (.text 9), .gen (.nonce 7)])) :=
    synth.mpair (synth.crypt (synth.inj hk) (analz.inj (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨bob, rfl⟩)))))))
      (synth.crypt (synth.inj (analz.inj (Or.inl rfl))) hk)
  refine ⟨Run.recv (contacts := some) (now := 0) (e := ccEnv) h4 hB hX rfl, hA, hB, List.mem_cons_self .., ?_⟩
  intro b n q time t h
  simp [ccTrace] at h

/-- The real `Core.receive` refuses the replayed signature at check 3. -/
example : Core.receive Symbolic bob some (window 0) (fun _ => 0) ccMsg =
    .error (.notForChat "not signed for lean-chat") := rfl

/-! ## Replay -/

/-- `Core.receive` without check 6: checks 1–5 and 7, whatever the number. -/
def receiveNoCheck6 : Receiver := fun me contacts clock _ X =>
  (Core.authenticate Symbolic me contacts X).bind (Core.onTime Symbolic clock)

/-- Alice's message to Bob: id 1, number 0, time 0, body 1, session key 1. -/
def rpMsg : Msg := sealed bob 1 (chatSig alice (encodeEnv ⟨alice, bob, 1, 0, 0, 1⟩))

def rpTrace : List Event :=
  [.delivered bob alice 1 0 0 1 0, .delivered bob alice 1 0 0 1 0,
   .says alice bob rpMsg, .sent alice bob 1 0 0 1]

/-- **Without check 6, a message is delivered twice**: the attacker sends Bob Alice's message again. -/
theorem replay_attack :
    Run receiveNoCheck6 {.spy} rpTrace ∧
      (rpTrace.filter (· = .delivered bob alice 1 0 0 1 0)).length = 2 := by
  have hA : alice ∉ ({.spy} : Set Agent) := fun h => by cases h
  have hB : bob ∉ ({.spy} : Set Agent) := fun h => by cases h
  have h1 : Run receiveNoCheck6 {.spy} [.says alice bob rpMsg, .sent alice bob 1 0 0 1] :=
    Run.send Run.nil hA (by rintro ⟨_, h, _⟩; cases h) (by rintro ⟨_, h, hl⟩; cases h; exact hl)
      (by rintro ⟨_, h, _⟩; cases h) (compose_eq alice bob 1 0 0 1 1)
  have h2 : Run receiveNoCheck6 {.spy}
      [.delivered bob alice 1 0 0 1 0, .says alice bob rpMsg, .sent alice bob 1 0 0 1] :=
    Run.recv (contacts := some) (e := ⟨alice, bob, 1, 0, 0, 1⟩) h1 hB
      (synth.inj (analz.inj (mem_insert _ _))) rfl
  exact ⟨Run.recv (contacts := some) (e := ⟨alice, bob, 1, 0, 0, 1⟩) h2 hB
    (synth.inj (analz.inj (mem_insert _ _))) rfl, by decide⟩

/-- The real `Core.receive` refuses the second copy at check 6. -/
example : Core.receive Symbolic bob some (window 0) (nextIn [.delivered bob alice 1 0 0 1 0] bob) rpMsg =
    .error .replay := rfl

end LeanChat.Model.Attacks
