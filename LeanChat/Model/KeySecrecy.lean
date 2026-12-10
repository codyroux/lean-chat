import LeanChat.Model.Trace

/-!
# Long-term key secrecy and regularity (`docs/PLAN.md` §6.3, Stage 26)

Facts about every run, proved by induction over the trace rules. None depends on how messages are
received (a `recv` event adds nothing to the traffic), so they are stated for `Run rcv bad` with any
receive function, and hold for `Trace bad` in particular.

* **Long-term keys.** No long-term key enters the traffic: one is a part of what the attacker sees
  only if it knew it from the start (`longTerm_parts_spies`). So an honest agent's private keys
  are never seen, let alone learned (`priEK_parts_spies`, `priSK_parts_spies`, and the `analz`
  forms): the attacker has them exactly for the compromised agents.
* **Where chat signatures come from.** A chat-tagged signature by an honest agent anywhere in the
  traffic is on an envelope that agent composed in a `send` event, with exactly that envelope's
  fields (`chatSig_parts_spies`; on an envelope term, `chatSig_encodeEnv_parts_spies`: the
  envelope names its signer and was sent as is). The `oracle` rule never makes one: its signatures
  carry another tag (`oracle_not_chatSig`). This is the regularity lemma behind authenticity.
* **Regularity of events.** A `sent` event is always next to the message it composed
  (`sent_says`); `sent` and `delivered` events are by honest agents.
* **Freshness.** What an event contains is `used` from then on (`used_of_says`, `used_of_sent`,
  `used_of_delivered`), so a value fresh at a `send` is in no earlier event. Hence a message id, or a
  body, belongs to at most one `sent` event (`sent_unique_nonce`, `sent_unique_text`).
-/

namespace LeanChat.Model

open Set Protocol Sym

variable {rcv : Receiver} {bad : Set Agent} {evs : List Event}

/-! ## The attacker's initial knowledge -/

theorem initSpies_subset_spies : initSpies bad ⊆ spies bad evs := by
  induction evs with
  | nil => exact Subset.refl _
  | cons ev evs ih => exact Subset.trans ih (spies_mono ev)

/-- The attacker starts with keys only. -/
theorem mem_initSpies {x : Msg} (h : x ∈ initSpies bad) : ∃ k, x = .key k ∧ k.LongTerm := by
  rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl | rfl⟩ <;> exact ⟨_, rfl, trivial⟩

@[simp] theorem parts_initSpies : parts (initSpies bad) = initSpies bad := by
  apply Subset.antisymm _ parts_increasing
  intro z hz
  induction hz with
  | inj h => exact h
  | fst _ ih | snd _ ih | body _ ih | signed _ ih =>
    obtain ⟨_, h, _⟩ := mem_initSpies ih; cases h

theorem priEK_mem_initSpies {a : Agent} : Msg.key (.priEK a) ∈ initSpies bad ↔ a ∈ bad := by
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨b, hb, h | h⟩) <;> cases h
    exact hb
  · exact fun h => Or.inr (Or.inr ⟨a, h, Or.inl rfl⟩)

theorem priSK_mem_initSpies {a : Agent} : Msg.key (.priSK a) ∈ initSpies bad ↔ a ∈ bad := by
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨b, hb, h | h⟩) <;> cases h
    exact hb
  · exact fun h => Or.inr (Or.inr ⟨a, h, Or.inr rfl⟩)

/-! ## What the attacker invents -/

theorem Msg.Inventable.atomic {x : Msg} (h : x.Inventable) : x.Atomic := by
  unfold Msg.Inventable at h; split at h <;> trivial

theorem Msg.Inventable.not_longTerm {x : Msg} {k : Key} (h : x.Inventable) (e : x = .key k) :
    ¬ k.LongTerm := by
  subst e; unfold Msg.Inventable at h; split at h <;> rename_i he
  · cases he
  · cases he
  · cases he; exact id
  · exact h.elim

/-! ## Long-term keys -/

/-- **No long-term key enters the traffic**: it is seen only if the attacker had it from the start. -/
theorem longTerm_parts_spies (h : Run rcv bad evs) {k : Key} (hk : k.LongTerm)
    (hs : Msg.key k ∈ parts (spies bad evs)) : Msg.key k ∈ initSpies bad := by
  induction h with
  | nil => simpa using hs
  | fake _ hX ih => exact ih (by simpa [fake_parts_key hX] using hs)
  | gen _ hx _ ih =>
    rw [spies_gen, parts_insert_atom hx.atomic] at hs
    rcases hs with e | hs
    · exact absurd hk (hx.not_longTerm e.symm)
    · exact ih hs
  | send _ _ _ _ _ _ hX ih =>
    rw [compose_eq] at hX; cases hX
    simp [sealed, chatSig, encodeEnv] at hs
    rcases hs with rfl | hs
    · exact absurd hk id
    · exact ih hs
  | recv _ _ _ _ ih | skip _ _ _ ih => exact ih (by simpa using hs)
  | oracle _ _ hX ih => exact ih (by simpa [fake_parts_key hX] using hs)
  | rotate _ _ _ ih => exact ih (by simpa [rotSig] using hs)
  | adopt _ _ _ ih => exact ih (by simpa using hs)

theorem longTerm_analz_spies (h : Run rcv bad evs) {k : Key} (hk : k.LongTerm)
    (hs : Msg.key k ∈ analz (spies bad evs)) : Msg.key k ∈ initSpies bad :=
  longTerm_parts_spies h hk (analz_subset_parts hs)

/-- An agent's private encryption key is seen exactly when the agent is compromised. -/
theorem priEK_parts_spies (h : Run rcv bad evs) {a : Agent} :
    Msg.key (.priEK a) ∈ parts (spies bad evs) ↔ a ∈ bad :=
  ⟨fun hs => priEK_mem_initSpies.mp (longTerm_parts_spies h trivial hs),
   fun ha => parts.inj (initSpies_subset_spies (priEK_mem_initSpies.mpr ha))⟩

theorem priEK_analz_spies (h : Run rcv bad evs) {a : Agent} :
    Msg.key (.priEK a) ∈ analz (spies bad evs) ↔ a ∈ bad :=
  ⟨fun hs => (priEK_parts_spies h).mp (analz_subset_parts hs),
   fun ha => analz.inj (initSpies_subset_spies (priEK_mem_initSpies.mpr ha))⟩

/-- An agent's private signing key is seen exactly when the agent is compromised. -/
theorem priSK_parts_spies (h : Run rcv bad evs) {a : Agent} :
    Msg.key (.priSK a) ∈ parts (spies bad evs) ↔ a ∈ bad :=
  ⟨fun hs => priSK_mem_initSpies.mp (longTerm_parts_spies h trivial hs),
   fun ha => parts.inj (initSpies_subset_spies (priSK_mem_initSpies.mpr ha))⟩

theorem priSK_analz_spies (h : Run rcv bad evs) {a : Agent} :
    Msg.key (.priSK a) ∈ analz (spies bad evs) ↔ a ∈ bad :=
  ⟨fun hs => (priSK_parts_spies h).mp (analz_subset_parts hs),
   fun ha => analz.inj (initSpies_subset_spies (priSK_mem_initSpies.mpr ha))⟩

/-! ## Where chat signatures come from -/

/-- The `oracle` rule never makes a chat signature. -/
theorem oracle_not_chatSig {a a' : Agent} {j : Nat} {x y : Msg} :
    Msg.sign a ⦃.tag (.other j), x⦄ ≠ chatSig a' y := by
  intro h; cases h

/-- **A chat signature by an honest agent comes from a `send`**: it signs the envelope of a message
    that agent composed, and the `sent` event records that envelope's fields. -/
theorem chatSig_parts_spies (h : Run rcv bad evs) {A : Agent} (hA : A ∉ bad) {x : Msg}
    (hs : chatSig A x ∈ parts (spies bad evs)) :
    ∃ B n q time t, x = encodeEnv ⟨A, B, n, q, time, t⟩ ∧ Event.sent A B n q time t ∈ evs := by
  induction h with
  | nil =>
    simp only [spies_nil, parts_initSpies] at hs
    obtain ⟨_, e, _⟩ := mem_initSpies hs; cases e
  | fake hr hX ih =>
    rw [spies_says] at hs
    obtain ⟨B, n, q, time, t, hx, hm⟩ :=
      ih (fake_parts_sign hX (fun hk => hA ((priSK_analz_spies hr).mp hk)) hs)
    exact ⟨B, n, q, time, t, hx, List.mem_cons_of_mem _ hm⟩
  | gen _ hx _ ih =>
    rw [spies_gen, parts_insert_atom hx.atomic] at hs
    rcases hs with e | hs
    · have := hx.atomic; rw [← e] at this; exact this.elim
    · obtain ⟨B, n, q, time, t, hx, hm⟩ := ih hs
      exact ⟨B, n, q, time, t, hx, List.mem_cons_of_mem _ hm⟩
  | @send evs A' B' n q time k t X _ _ _ _ _ _ hX ih =>
    rw [compose_eq] at hX; cases hX
    simp only [spies_says, spies_sent] at hs
    simp [sealed, chatSig, encodeEnv] at hs
    rcases hs with ⟨rfl, rfl⟩ | hs
    · exact ⟨B', n, q, time, t, rfl, List.mem_cons_of_mem _ (List.mem_cons_self ..)⟩
    · obtain ⟨B, n, q, time, t, hx, hm⟩ := ih (by simpa [chatSig] using hs)
      exact ⟨B, n, q, time, t, hx, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
  | recv _ _ _ _ ih | skip _ _ _ ih =>
    obtain ⟨B, n, q, time, t, hx, hm⟩ := ih (by simpa using hs)
    exact ⟨B, n, q, time, t, hx, List.mem_cons_of_mem _ hm⟩
  | oracle hr _ hX ih =>
    simp [chatSig] at hs
    obtain ⟨B, n, q, time, t, hx, hm⟩ :=
      ih (fake_parts_sign hX (fun hk => hA ((priSK_analz_spies hr).mp hk)) hs)
    exact ⟨B, n, q, time, t, hx, List.mem_cons_of_mem _ hm⟩
  | rotate _ _ _ ih =>
    obtain ⟨B, n, q, time, t, hx, hm⟩ := ih (by simpa [rotSig, chatSig] using hs)
    exact ⟨B, n, q, time, t, hx, List.mem_cons_of_mem _ hm⟩
  | adopt _ _ _ ih =>
    obtain ⟨B, n, q, time, t, hx, hm⟩ := ih (by simpa using hs)
    exact ⟨B, n, q, time, t, hx, List.mem_cons_of_mem _ hm⟩

/-- The same, for a signature on an envelope: the envelope names its signer as sender, and the
    signer sent exactly that envelope's recipient, id, sequence number, time and body. -/
theorem chatSig_encodeEnv_parts_spies (h : Run rcv bad evs) {A : Agent} (hA : A ∉ bad) {e : Env}
    (hs : chatSig A (encodeEnv e) ∈ parts (spies bad evs)) :
    e.fromFpr = A ∧ Event.sent A e.toFpr e.msgId e.seq e.timestamp e.body ∈ evs := by
  obtain ⟨B, n, q, time, t, hx, hm⟩ := chatSig_parts_spies h hA hs
  cases encodeEnv_injective hx
  exact ⟨rfl, hm⟩

/-! ## Regularity of events -/

/-- A `sent` event is next to the message it composed. -/
theorem sent_says (h : Run rcv bad evs) {A B : Agent} {n q time t : Nat}
    (hs : Event.sent A B n q time t ∈ evs) :
    ∃ k, Event.says A B (sealed B k (chatSig A (encodeEnv ⟨A, B, n, q, time, t⟩))) ∈ evs := by
  induction h with
  | nil => cases hs
  | @send evs A' B' n' q' time' k t' X _ _ _ _ _ _ hX ih =>
    rw [compose_eq] at hX; cases hX
    simp only [List.mem_cons, Event.sent.injEq, reduceCtorEq, false_or] at hs
    rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | hs
    · exact ⟨k, List.mem_cons_self ..⟩
    · obtain ⟨k, hm⟩ := ih hs
      exact ⟨k, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
  | fake _ _ ih | gen _ _ _ ih | recv _ _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    obtain ⟨k, hm⟩ := ih hs
    exact ⟨k, List.mem_cons_of_mem _ hm⟩

/-- Only honest agents send. -/
theorem sent_honest (h : Run rcv bad evs) {A B : Agent} {n q time t : Nat}
    (hs : Event.sent A B n q time t ∈ evs) : A ∉ bad := by
  induction h with
  | nil => cases hs
  | @send evs A' B' n' q' time' k t' X _ hA _ _ _ _ _ ih =>
    simp only [List.mem_cons, Event.sent.injEq, reduceCtorEq, false_or] at hs
    rcases hs with ⟨rfl, _⟩ | hs
    · exact hA
    · exact ih hs
  | fake _ _ ih | gen _ _ _ ih | recv _ _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    exact ih hs

/-- Only honest agents deliver. -/
theorem delivered_honest (h : Run rcv bad evs) {B A : Agent} {n q time t now : Nat}
    (hd : Event.delivered B A n q time t now ∈ evs) : B ∉ bad := by
  induction h with
  | nil => cases hd
  | recv _ hB _ _ ih =>
    simp only [List.mem_cons, Event.delivered.injEq] at hd
    rcases hd with ⟨rfl, _⟩ | hd
    · exact hB
    · exact ih hd
  | send _ _ _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    exact ih hd
  | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    exact ih hd

/-! ## Freshness -/

/-- What was said is used from then on. -/
theorem used_of_says {a b : Agent} {x : Msg} (h : Event.says a b x ∈ evs) : parts {x} ⊆ used evs := by
  induction evs with
  | nil => cases h
  | cons ev evs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact subset_union_left _ _
    · exact Subset.trans (ih h) (used_mono ev)

/-- The id and the body of a `sent` event are used from then on. -/
theorem used_of_sent {a b : Agent} {n q time t : Nat} (h : Event.sent a b n q time t ∈ evs) :
    Msg.nonce n ∈ used evs ∧ Msg.text t ∈ used evs := by
  induction evs with
  | nil => cases h
  | cons ev evs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨used_mono ev h1, used_mono ev h2⟩

/-- The id and the body of a `delivered` event are used from then on. -/
theorem used_of_delivered {b a : Agent} {n q time t now : Nat} (h : Event.delivered b a n q time t now ∈ evs) :
    Msg.nonce n ∈ used evs ∧ Msg.text t ∈ used evs := by
  induction evs with
  | nil => cases h
  | cons ev evs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · obtain ⟨h1, h2⟩ := ih h
      exact ⟨used_mono ev h1, used_mono ev h2⟩

/-- A message id belongs to at most one `sent` event. -/
theorem sent_unique_nonce (h : Run rcv bad evs) {A A' B B' : Agent} {n q q' time time' t t' : Nat}
    (h1 : Event.sent A B n q time t ∈ evs) (h2 : Event.sent A' B' n q' time' t' ∈ evs) :
    A = A' ∧ B = B' ∧ q = q' ∧ time = time' ∧ t = t' := by
  induction h with
  | nil => cases h1
  | @send evs A₀ B₀ n₀ q₀ time₀ k t₀ X _ _ hn _ _ _ _ ih =>
    simp only [List.mem_cons, Event.sent.injEq, reduceCtorEq, false_or] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | h1 <;>
      rcases h2 with ⟨rfl, rfl, e, rfl, rfl, rfl⟩ | h2
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd (used_of_sent h2).1 hn
    · subst e; exact absurd (used_of_sent h1).1 hn
    · exact ih h1 h2
  | fake _ _ ih | gen _ _ _ ih | recv _ _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h1 h2
    exact ih h1 h2

/-- A body belongs to at most one `sent` event. -/
theorem sent_unique_text (h : Run rcv bad evs) {A A' B B' : Agent} {n n' q q' time time' t : Nat}
    (h1 : Event.sent A B n q time t ∈ evs) (h2 : Event.sent A' B' n' q' time' t ∈ evs) :
    A = A' ∧ B = B' ∧ n = n' ∧ q = q' ∧ time = time' := by
  induction h with
  | nil => cases h1
  | @send evs A₀ B₀ n₀ q₀ time₀ k t₀ X _ _ _ _ ht _ _ ih =>
    simp only [List.mem_cons, Event.sent.injEq, reduceCtorEq, false_or] at h1 h2
    rcases h1 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | h1 <;>
      rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, e⟩ | h2
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact absurd (used_of_sent h2).2 ht
    · subst e; exact absurd (used_of_sent h1).2 ht
    · exact ih h1 h2
  | fake _ _ ih | gen _ _ _ ih | recv _ _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h1 h2
    exact ih h1 h2

end LeanChat.Model
