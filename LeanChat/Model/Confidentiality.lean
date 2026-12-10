import LeanChat.Model.SessionKeys

/-!
# Confidentiality (`docs/PLAN.md` §6.3, Stage 28)

**Only the intended recipient can read a message** (`confidentiality`): when an agent sends body `t`
to an honest `B`,
* the attacker never learns `text t` (`text_secret`), and
* no client but `B`'s delivers a message with body `t` (`delivered_only_to`).

Text secrecy holds for every run, whatever its receive function. It is proved like session-key
secrecy (Stage 27), with the same single-message lemmas: what an honest message teaches is
computed exactly (`analz_send_text`). Bodies are fresh at each `send`, so the body identifies the
send; no statement about the trace's shape is needed.

"Delivered only to `B`" is about the client's code, so it is stated for `Trace`. A client delivers
only what is sealed to it and names it as recipient (check 5, through `Sym.receive_eq_ok`). The
signed envelope inside is either one an honest agent sent (and bodies belong to one `sent` event,
`sent_unique_text`, so that agent sent it to `B`), or one the attacker could build, which would
need the secret text (`chatSig_parts_spies_origin`).

Sharpness: a body sent to a compromised agent is learned (`text_analz_of_bad`).
-/

namespace LeanChat.Model

open Set Protocol Sym

/-! ## One sealed message -/

theorem text_mem_analz_insert_chatSig {H : Set Msg} {A : Agent} {e : Env} {x : Nat} :
    Msg.text x ∈ analz (insert (chatSig A (encodeEnv e)) H) ↔ x = e.body ∨ Msg.text x ∈ analz H := by
  simp [chatSig, encodeEnv]

/-- Inverting a pair the attacker can build: it can build both components. -/
theorem mpair_mem_synth_analz {H : Set Msg} {x y : Msg} (h : ⦃x, y⦄ ∈ synth (analz H)) :
    x ∈ synth (analz H) ∧ y ∈ synth (analz H) := by
  rcases mpair_mem_synth.mp h with h | h
  · exact ⟨synth.inj (analz.fst h), synth.inj (analz.snd h)⟩
  · exact h

/-- Building an envelope needs its body. -/
theorem body_mem_analz_of_synth {H : Set Msg} {e : Env} (h : encodeEnv e ∈ synth (analz H)) :
    Msg.text e.body ∈ analz H :=
  text_mem_synth.mp (mpair_mem_synth_analz (mpair_mem_synth_analz (mpair_mem_synth_analz
    (mpair_mem_synth_analz (mpair_mem_synth_analz h).2).2).2).2).2

variable {rcv : Receiver} {bad : Set Agent} {evs : List Event}

/-- **The message of a `send`.** With a fresh session key, the attacker learns the texts it knew, plus
    the body exactly when the recipient is compromised. -/
theorem analz_send_text (h : Run rcv bad evs) {A B : Agent} {k : Nat} {e : Env}
    (hk : Msg.key (.sess k) ∉ used evs) {x : Nat} :
    Msg.text x ∈ analz (insert (sealed B k (chatSig A (encodeEnv e))) (spies bad evs)) ↔
      Msg.text x ∈ analz (spies bad evs) ∨ (x = e.body ∧ B ∈ bad) := by
  by_cases hB : B ∈ bad
  · have hkf : Key.sess k ∉ keysFor (analz (insert (chatSig A (encodeEnv e)) (spies bad evs))) := by
      rw [keysFor_analz_insert_chatSig]; exact not_mem_keysFor_of_unused h hk
    rw [analz_insert_sealed_open ((priEK_analz_spies h).mpr hB) hkf]
    simp only [mem_insert_iff, sealed, reduceCtorEq, false_or, text_mem_analz_insert_chatSig]
    simp [hB, or_comm]
  · rw [analz_insert_sealed (fun h' => hB ((priEK_analz_spies h).mp h'))
      (not_mem_analz_spies_of_fresh hk)]
    simp [sealed, hB]

/-! ## Text secrecy -/

/-- **The body of a message sent to an honest recipient is never learned.** -/
theorem text_secret (h : Run rcv bad evs) {A B : Agent} {n q time t : Nat}
    (hs : Event.sent A B n q time t ∈ evs) (hB : B ∉ bad) : Msg.text t ∉ analz (spies bad evs) := by
  induction h with
  | nil => cases hs
  | fake _ hX ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    rw [spies_says, fake_analz_text hX]; exact ih hs
  | gen hr hx hu ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    rw [spies_gen, analz_insert_fresh hr hx hu]
    rintro (e | ht)
    · exact hu (e ▸ (used_of_sent hs).2)
    · exact ih hs ht
  | @send evs A' B' n' q' time' k' t' X hr _ _ hk' ht' _ hX ih =>
    rw [compose_eq] at hX; cases hX
    rw [spies_says, spies_sent, analz_send_text hr hk']
    simp only [List.mem_cons, Event.sent.injEq, reduceCtorEq, false_or] at hs
    rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | hs
    · rintro (ht | ⟨-, hB'⟩)
      · exact not_mem_analz_spies_of_fresh ht' ht
      · exact hB hB'
    · rintro (ht | ⟨e, -⟩)
      · exact ih hs ht
      · cases e; exact ht' (used_of_sent hs).2
  | recv _ _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    simp only [spies_delivered, spies_skipped]; exact ih hs
  | oracle _ _ hX ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    rw [spies_says, analz_insert_sign]
    rintro (e | ht)
    · cases e
    · exact ih hs ((fake_analz_text (synth.mpair (synth.tag _) hX)).mp ht)
  | rotate _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    rw [spies_says, rotSig, analz_insert_sign]
    rintro (e | ht)
    · cases e
    · exact ih hs ((fake_analz_text (synth.mpair (synth.tag _) (rotPayload_synth _ _))).mp ht)
  | adopt _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    simp only [spies_adopted]; exact ih hs

/-- Sharpness: the body of a message sent to a compromised agent is learned. -/
theorem text_analz_of_bad (h : Run rcv bad evs) {A B : Agent} {n q time t : Nat}
    (hs : Event.sent A B n q time t ∈ evs) (hB : B ∈ bad) : Msg.text t ∈ analz (spies bad evs) := by
  obtain ⟨k, _, hsuf⟩ := sent_suffix h hs
  have hm := hsuf.subset (List.mem_cons_self ..)
  have hc : Msg.crypt (.sess k) (chatSig A (encodeEnv ⟨A, B, n, q, time, t⟩)) ∈ analz (spies bad evs) :=
    analz.snd (analz.inj (mem_spies_of_says hm))
  have hsig := analz.signed (analz.decrypt hc (sessKey_analz_of_bad h hB hm))
  exact analz.snd (analz.snd (analz.snd (analz.snd (analz.snd (analz.snd hsig)))))

/-! ## Where a chat signature comes from, for any signer -/

/-- A chat signature in a fake message is in the traffic already, or the attacker can build what it
    signs. -/
theorem chatSig_parts_insert_fake {H : Set Msg} {X x : Msg} {a : Agent} (hX : X ∈ synth (analz H))
    (hs : chatSig a x ∈ parts (insert X H)) : chatSig a x ∈ parts H ∨ x ∈ synth (analz H) := by
  rcases fake_parts_insert hX hs with hs | hs
  · rcases sign_mem_synth.mp hs with hs | ⟨hs, _⟩
    · exact Or.inl (analz_subset_parts hs)
    · exact Or.inr (mpair_mem_synth_analz hs).2
  · exact Or.inl hs

private theorem origin_mono {a : Agent} {x : Msg} (ev : Event) :
    ((∃ B n q time t, x = encodeEnv ⟨a, B, n, q, time, t⟩ ∧ Event.sent a B n q time t ∈ evs) ∨
        x ∈ synth (analz (spies bad evs))) →
      ((∃ B n q time t, x = encodeEnv ⟨a, B, n, q, time, t⟩ ∧ Event.sent a B n q time t ∈ ev :: evs) ∨
        x ∈ synth (analz (spies bad (ev :: evs))))
  | .inl ⟨B, n, q, time, t, hx, hm⟩ => .inl ⟨B, n, q, time, t, hx, List.mem_cons_of_mem _ hm⟩
  | .inr hx => .inr (synth_analz_mono (spies_mono ev) hx)

/-- **Every chat signature in the traffic** is on an envelope its signer sent, or on something the
    attacker can build (it signed it with a compromised key). -/
theorem chatSig_parts_spies_origin (h : Run rcv bad evs) {a : Agent} {x : Msg}
    (hs : chatSig a x ∈ parts (spies bad evs)) :
    (∃ B n q time t, x = encodeEnv ⟨a, B, n, q, time, t⟩ ∧ Event.sent a B n q time t ∈ evs) ∨
      x ∈ synth (analz (spies bad evs)) := by
  induction h with
  | nil =>
    simp only [spies_nil, parts_initSpies] at hs
    obtain ⟨_, e, _⟩ := mem_initSpies hs; cases e
  | fake _ hX ih =>
    rw [spies_says] at hs
    rcases chatSig_parts_insert_fake hX hs with hs | hx
    · exact origin_mono _ (ih hs)
    · exact Or.inr (synth_analz_mono (spies_mono _) hx)
  | gen _ hx _ ih =>
    rw [spies_gen, parts_insert_atom hx.atomic] at hs
    rcases hs with e | hs
    · have := hx.atomic; rw [← e] at this; exact this.elim
    · exact origin_mono _ (ih hs)
  | @send evs A' B' n q time k t X _ _ _ _ _ _ hX ih =>
    rw [compose_eq] at hX; cases hX
    simp only [spies_says, spies_sent] at hs
    simp [sealed, chatSig, encodeEnv] at hs
    rcases hs with ⟨rfl, rfl⟩ | hs
    · exact Or.inl ⟨B', n, q, time, t, rfl, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    · exact origin_mono _ (origin_mono _ (ih (by simpa [chatSig] using hs)))
  | recv _ _ _ _ ih | skip _ _ _ ih => exact origin_mono _ (ih (by simpa using hs))
  | oracle _ _ hX ih =>
    simp [chatSig] at hs
    rcases chatSig_parts_insert_fake hX hs with hs | hx
    · exact origin_mono _ (ih hs)
    · exact Or.inr (synth_analz_mono (spies_mono _) hx)
  | rotate _ _ _ ih => exact origin_mono _ (ih (by simpa [rotSig, chatSig] using hs))
  | adopt _ _ _ ih => exact origin_mono _ (ih (by simpa using hs))

/-! ## Delivered only to the recipient -/

/-- **Only the recipient delivers a message**: a client that delivers body `t`, sent to honest `B`,
    is `B`'s. -/
theorem delivered_only_to {bad : Set Agent} {evs : List Event} (h : Trace bad evs)
    {A B C a : Agent} {n q m r time time' t now : Nat}
    (hs : Event.sent A B n q time t ∈ evs) (hB : B ∉ bad) (hd : Event.delivered C a m r time' t now ∈ evs) :
    C = B := by
  induction h with
  | nil => cases hs
  | @recv evs C' contacts X e _ hr _ hX hrcv ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    simp only [List.mem_cons, Event.delivered.injEq] at hd
    rcases hd with ⟨rfl, -, -, -, -, rfl, -⟩ | hd
    · obtain ⟨⟨k, rfl⟩, hto, -, -, -⟩ := receive_eq_ok.mp hrcv
      have hp : chatSig e.fromFpr (encodeEnv e) ∈ parts (insert (sealed C k
          (chatSig e.fromFpr (encodeEnv e))) (spies bad evs)) :=
        parts.body (parts.snd (parts.inj (mem_insert _ _)))
      have hsecret := text_secret hr hs hB
      rcases chatSig_parts_insert_fake hX hp with hp | hx
      · rcases chatSig_parts_spies_origin hr hp with ⟨B', n', q', time'', t', he, hm⟩ | hx
        · have he' := encodeEnv_injective he
          have hb : e.body = t' := congrArg Envelope.body he'
          rw [hb] at hs
          rw [← hto, congrArg Envelope.toFpr he', (sent_unique_text hr hs hm).2.1]
        · exact absurd (body_mem_analz_of_synth hx) hsecret
      · exact absurd (body_mem_analz_of_synth hx) hsecret
    · exact ih hs hd
  | @send evs A' B' n' q' time'' k t' X _ _ _ _ ht' _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    simp only [List.mem_cons, Event.sent.injEq, reduceCtorEq, false_or] at hs
    rcases hs with ⟨-, -, -, -, -, rfl⟩ | hs
    · exact absurd (used_of_delivered hd).2 ht'
    · exact ih hs hd
  | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs hd
    exact ih hs hd

/-! ## The theorem -/

/-- **Confidentiality** (§6.3): when an agent sends body `t` to an honest `B`, the attacker never
    learns `t`, and no client but `B`'s delivers it. -/
theorem confidentiality {bad : Set Agent} {evs : List Event} (h : Trace bad evs)
    {A B : Agent} {n q time t : Nat} (hs : Event.sent A B n q time t ∈ evs) (hB : B ∉ bad) :
    Msg.text t ∉ analz (spies bad evs) ∧
      ∀ C a m r time' now, Event.delivered C a m r time' t now ∈ evs → C = B :=
  ⟨text_secret h hs hB, fun _ _ _ _ _ _ hd => delivered_only_to h hs hB hd⟩

end LeanChat.Model
