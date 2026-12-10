import LeanChat.Model.SessionKeys

/-!
# Rotation, symbolically (`docs/PLAN.md` §10.4, Stage 43)

A user retires a key by naming its successor in a rotation notice (D19). In the model, agents are
keys: honest `A` names `A'` with the term

```
rotSig A A' = sign A ⦃tag rotate, ⦃agent A, agent A'⦄⦄
```

(the `rotate` rule; the attacker sees it), and honest `B` **adopts** a notice it can be given, that
is any `rotSig A A'` the attacker can build, recording `adopted B A A'` (the `adopt` rule): what a
client does when it moves its contact from `A` to `A'`.

The rotation tag is a context of its own: `send` signs only with the chat tag, and the `oracle` rule
only with `other` tags (what honest keys sign elsewhere; `signatureDomain` on bytes, Stage 45). So
a rotation signature by an honest agent can only come from a `rotate` step.

Proved:
* `rotSig_parts_spies`: a rotation-tagged signature by an honest agent anywhere in the traffic is a
  notice that agent made, naming the successor it names.
* `rotation_authentic`: **if honest `B` adopted `A → A'` and `A` is honest, then `A` named `A'`.**
  An attacker without `A`'s key cannot move `A`'s contacts to a key of its choosing.
* `rotation_possible`: non-vacuity; an honest rotation is adopted.
* `adopted_of_bad`: sharpness; with `A`'s key, the attacker makes any rotation adopted.
-/

namespace LeanChat.Model

open Set Protocol Sym

variable {rcv : Receiver} {bad : Set Agent} {evs : List Event}

/-- **Where rotation signatures come from**: a rotation-tagged signature by an honest agent in the
    traffic is a notice that agent made. -/
theorem rotSig_parts_spies (h : Run rcv bad evs) {A : Agent} (hA : A ∉ bad) {y : Msg}
    (hs : Msg.sign A ⦃.tag .rotate, y⦄ ∈ parts (spies bad evs)) :
    ∃ A', y = ⦃.agent A, .agent A'⦄ ∧ Event.says A .spy (rotSig A A') ∈ evs := by
  induction h with
  | nil =>
    simp only [spies_nil, parts_initSpies] at hs
    obtain ⟨_, e, _⟩ := mem_initSpies hs; cases e
  | fake hr hX ih =>
    rw [spies_says] at hs
    obtain ⟨A', hy, hm⟩ := ih (fake_parts_sign hX (fun hk => hA ((priSK_analz_spies hr).mp hk)) hs)
    exact ⟨A', hy, List.mem_cons_of_mem _ hm⟩
  | gen _ hx _ ih =>
    rw [spies_gen, parts_insert_atom hx.atomic] at hs
    rcases hs with e | hs
    · have := hx.atomic; rw [← e] at this; exact this.elim
    · obtain ⟨A', hy, hm⟩ := ih hs
      exact ⟨A', hy, List.mem_cons_of_mem _ hm⟩
  | send _ _ _ _ _ _ hX ih =>
    rw [compose_eq] at hX; cases hX
    simp only [spies_says, spies_sent] at hs
    simp [sealed, chatSig, encodeEnv] at hs
    obtain ⟨A', hy, hm⟩ := ih hs
    exact ⟨A', hy, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)⟩
  | recv _ _ _ _ ih | skip _ _ _ ih | adopt _ _ _ ih =>
    obtain ⟨A', hy, hm⟩ := ih (by simpa using hs)
    exact ⟨A', hy, List.mem_cons_of_mem _ hm⟩
  | oracle hr _ hX ih =>
    simp at hs
    obtain ⟨A', hy, hm⟩ := ih (fake_parts_sign hX (fun hk => hA ((priSK_analz_spies hr).mp hk)) hs)
    exact ⟨A', hy, List.mem_cons_of_mem _ hm⟩
  | @rotate evs A₀ A₁ _ _ _ ih =>
    simp [rotSig] at hs
    rcases hs with ⟨rfl, rfl⟩ | hs
    · exact ⟨A₁, rfl, List.mem_cons_self ..⟩
    · obtain ⟨A', hy, hm⟩ := ih hs
      exact ⟨A', hy, List.mem_cons_of_mem _ hm⟩

/-- **Rotation is authentic**: if honest `B` adopted the rotation of `A` to `A'`, and `A` is honest,
    then `A` named `A'` as its successor. -/
theorem rotation_authentic (h : Run rcv bad evs) {B A A' : Agent} (hA : A ∉ bad)
    (hd : Event.adopted B A A' ∈ evs) : Event.says A .spy (rotSig A A') ∈ evs := by
  induction h with
  | nil => cases hd
  | @adopt evs B₀ A₀ A₁ hr _ hX ih =>
    simp only [List.mem_cons, Event.adopted.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl⟩ | hd
    · have hp : rotSig A A' ∈ parts (spies bad evs) := by
        rcases sign_mem_synth.mp hX with hX | ⟨_, hk⟩
        · exact analz_subset_parts hX
        · exact absurd ((priSK_analz_spies hr).mp hk) hA
      obtain ⟨A'', hy, hm⟩ := rotSig_parts_spies hr hA hp
      simp only [Msg.mpair.injEq, Msg.agent.injEq, true_and] at hy
      subst hy
      exact List.mem_cons_of_mem _ hm
    · exact List.mem_cons_of_mem _ (ih hd)
  | send _ _ _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hd))
  | fake _ _ ih | gen _ _ _ ih | recv _ _ _ _ ih | oracle _ _ _ ih | skip _ _ _ ih | rotate _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    exact List.mem_cons_of_mem _ (ih hd)

/-- Non-vacuity: honest `A` names `A'`, and honest `B` adopts it. -/
theorem rotation_possible {A A' B : Agent} (hA : A ∉ bad) (hB : B ∉ bad) :
    Trace bad [.adopted B A A', .says A .spy (rotSig A A')] :=
  Run.adopt (Run.rotate Run.nil hA (fun _ h => by cases h)) hB (synth.inj (analz.inj (mem_insert _ _)))

/-! ## One successor (Stage 51, D31) -/

/-- **A notice by an honest agent that the attacker can show is one it made.** -/
theorem rotSig_synth (h : Run rcv bad evs) {A A' : Agent} (hA : A ∉ bad)
    (hX : rotSig A A' ∈ synth (analz (spies bad evs))) : Event.says A .spy (rotSig A A') ∈ evs := by
  have hp : rotSig A A' ∈ parts (spies bad evs) := by
    rcases sign_mem_synth.mp hX with hX | ⟨_, hk⟩
    · exact analz_subset_parts hX
    · exact absurd ((priSK_analz_spies h).mp hk) hA
  obtain ⟨A'', hy, hm⟩ := rotSig_parts_spies h hA hp
  simp only [Msg.mpair.injEq, Msg.agent.injEq, true_and] at hy
  subst hy
  exact hm

theorem says_rotSig_inj {A A₀ X Y : Agent}
    (e : Event.says A .spy (rotSig A X) = Event.says A₀ .spy (rotSig A₀ Y)) : A = A₀ ∧ X = Y := by
  simp only [Event.says.injEq, rotSig, Msg.sign.injEq, Msg.mpair.injEq, Msg.agent.injEq, true_and] at e
  exact ⟨e.1, e.2.2.2⟩

/-- **An honest key names one successor**: the notices honest `A` made all name the same key. -/
theorem rotSig_unique (h : Run rcv bad evs) {A : Agent} (hA : A ∉ bad) {A₁ A₂ : Agent}
    (h1 : Event.says A .spy (rotSig A A₁) ∈ evs) (h2 : Event.says A .spy (rotSig A A₂) ∈ evs) :
    A₁ = A₂ := by
  induction h with
  | nil => cases h1
  | @fake evs B X hr hX ih =>
    have old : ∀ {A₀}, Event.says A .spy (rotSig A A₀) ∈ Event.says .spy B X :: evs →
        Event.says A .spy (rotSig A A₀) ∈ evs := by
      intro A₀ hm
      rcases List.mem_cons.mp hm with e | hm
      · simp only [Event.says.injEq] at e
        obtain ⟨rfl, -, rfl⟩ := e
        exact rotSig_synth hr hA hX
      · exact hm
    exact ih (old h1) (old h2)
  | send _ _ _ _ _ _ hX ih =>
    rw [compose_eq] at hX; cases hX
    exact ih (by simpa [rotSig, sealed] using h1) (by simpa [rotSig, sealed] using h2)
  | oracle _ _ _ ih =>
    exact ih (by simpa [rotSig] using h1) (by simpa [rotSig] using h2)
  | gen _ _ _ ih | recv _ _ _ _ ih | skip _ _ _ ih | adopt _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h1 h2
    exact ih h1 h2
  | rotate _ _ hfirst ih =>
    rcases List.mem_cons.mp h1 with e1 | o1 <;> rcases List.mem_cons.mp h2 with e2 | o2
    · obtain ⟨_, rfl⟩ := says_rotSig_inj e1
      exact (says_rotSig_inj e2).2.symm
    · obtain ⟨rfl, rfl⟩ := says_rotSig_inj e1
      exact (hfirst _ o2).symm
    · obtain ⟨rfl, rfl⟩ := says_rotSig_inj e2
      exact hfirst _ o1
    · exact ih o1 o2

/-- **Two successors mean a leaked key** (D31): if the attacker can show notices by `A` naming two
    different keys, `A`'s signing key is the attacker's. An honest client that sees a second notice
    from a key it moved away from, naming another key, may treat the key as compromised. -/
theorem two_successors_leaked (h : Run rcv bad evs) {A A₁ A₂ : Agent}
    (h1 : rotSig A A₁ ∈ synth (analz (spies bad evs))) (h2 : rotSig A A₂ ∈ synth (analz (spies bad evs)))
    (hne : A₁ ≠ A₂) : A ∈ bad :=
  Classical.byContradiction fun hA => hne (rotSig_unique h hA (rotSig_synth h hA h1) (rotSig_synth h hA h2))

/-- **Two adoptions naming different successors mean a leaked key**: honest clients that moved from
    `A` to different keys were shown a notice that was not `A`'s. -/
theorem two_adoptions_leaked (h : Run rcv bad evs) {A A₁ A₂ B₁ B₂ : Agent}
    (h1 : Event.adopted B₁ A A₁ ∈ evs) (h2 : Event.adopted B₂ A A₂ ∈ evs) (hne : A₁ ≠ A₂) : A ∈ bad :=
  Classical.byContradiction fun hA =>
    hne (rotSig_unique h hA (rotation_authentic h hA h1) (rotation_authentic h hA h2))

/-- Non-vacuity of the premise: an honest key's two notices naming the same successor are a run. -/
theorem rotation_twice {A A' : Agent} (hA : A ∉ bad) :
    Trace bad [.says A .spy (rotSig A A'), .says A .spy (rotSig A A')] :=
  Run.rotate (Run.rotate Run.nil hA (fun _ h => by cases h)) hA fun A'' h => by
    simp only [List.mem_singleton] at h
    exact (says_rotSig_inj h).2

/-- Sharpness: with `A`'s signing key, the attacker has any rotation of `A` adopted. -/
theorem adopted_of_bad {A A' B : Agent} (hA : A ∈ bad) (hB : B ∉ bad) :
    Trace bad [.adopted B A A'] :=
  Run.adopt Run.nil hB (synth.sign (synth.mpair (synth.tag _) (rotPayload_synth A A'))
    (analz.inj (Or.inr (Or.inr ⟨A, hA, Or.inr rfl⟩))))

end LeanChat.Model
