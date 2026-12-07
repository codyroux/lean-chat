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
  | @rotate evs A₀ A₁ _ _ ih =>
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
  | fake _ _ ih | gen _ _ _ ih | recv _ _ _ _ ih | oracle _ _ _ ih | skip _ _ _ ih | rotate _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    exact List.mem_cons_of_mem _ (ih hd)

/-- Non-vacuity: honest `A` names `A'`, and honest `B` adopts it. -/
theorem rotation_possible {A A' B : Agent} (hA : A ∉ bad) (hB : B ∉ bad) :
    Trace bad [.adopted B A A', .says A .spy (rotSig A A')] :=
  Run.adopt (Run.rotate Run.nil hA) hB (synth.inj (analz.inj (mem_insert _ _)))

/-- Sharpness: with `A`'s signing key, the attacker has any rotation of `A` adopted. -/
theorem adopted_of_bad {A A' B : Agent} (hA : A ∈ bad) (hB : B ∉ bad) :
    Trace bad [.adopted B A A'] :=
  Run.adopt Run.nil hB (synth.sign (synth.mpair (synth.tag _) (rotPayload_synth A A'))
    (analz.inj (Or.inr (Or.inr ⟨A, hA, Or.inr rfl⟩))))

end LeanChat.Model
