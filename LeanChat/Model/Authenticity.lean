import LeanChat.Model.Confidentiality

/-!
# Authenticity and no-replay (`docs/PLAN.md` §6.3, Stage 29)

For the runs of lean-chat (`Trace`, clients receiving with `Core.receive`), with the `oracle` rule
in the model (honest keys also sign anything outside chat):

* **Authenticity** (`authenticity`): when honest `B`'s client delivers id `n`, time `time`, body `t`
  as from honest `A`, then `A` sent exactly that to `B`. The envelope's signature is `A`'s chat
  signature (checks 2–4), which the attacker cannot make without `A`'s signing key; so it comes
  from `A`'s `send` (Stage 26, `chatSig_encodeEnv_parts_spies`), and the delivered fields are the
  envelope's, with `B` as recipient (check 5).
* **No replay** (`no_replay`, §6.3's form): no delivery happens twice. In fact `B` delivers id `n`
  from `A` at most once, whatever the time and body (`deliveries_le_one`): check 6 refuses what
  the seen-set, read from the trace, already holds.
* **Injective agreement** (`injective_agreement`): both together, for one delivery.

What each check contributes is shown in `Model.Attacks`: without check 5 a forwarded message
breaks authenticity (Carol delivers what Alice sent to Bob); without check 3 a signature made
outside chat does; without check 6 a message is delivered twice.
-/

namespace LeanChat.Model

open Set Protocol Sym

variable {bad : Set Agent} {evs : List Event}

/-! ## Authenticity -/

/-- **Authenticity** (§6.3): a message delivered as from an honest agent was sent by that agent, to
    the recipient that delivered it, with the same id, time and body. -/
theorem authenticity (h : Trace bad evs) {A B : Agent} {n time t : Nat}
    (hd : Event.delivered B A n time t ∈ evs) (hA : A ∉ bad) : Event.sent A B n time t ∈ evs := by
  induction h with
  | nil => cases hd
  | @recv evs B' contacts X e hr _ hX hrcv ih =>
    simp only [List.mem_cons, Event.delivered.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl, rfl, rfl⟩ | hd
    · obtain ⟨⟨k, rfl⟩, hto, -, -⟩ := receive_eq_ok.mp hrcv
      have hp : chatSig e.fromFpr (encodeEnv e) ∈ parts (insert (sealed B k
          (chatSig e.fromFpr (encodeEnv e))) (spies bad evs)) :=
        parts.body (parts.snd (parts.inj (mem_insert _ _)))
      -- The attacker lacks `A`'s signing key, so the signature was in the traffic already.
      have hp := fake_parts_sign hX (fun hk => hA ((priSK_analz_spies hr).mp hk)) hp
      obtain ⟨-, hm⟩ := chatSig_encodeEnv_parts_spies hr hA hp
      rw [hto] at hm
      exact List.mem_cons_of_mem _ hm
    · exact List.mem_cons_of_mem _ (ih hd)
  | send _ _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hd))
  | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    exact List.mem_cons_of_mem _ (ih hd)

/-! ## No replay -/

/-- **`B` delivers id `n` from `A` at most once**, whatever the time and body: check 6. -/
theorem deliveries_le_one (h : Trace bad evs) (B A : Agent) (n : Nat) :
    evs.countP (isDeliveryOf B A n) ≤ 1 := by
  induction h with
  | nil => simp
  | @recv evs B' contacts X e hr _ hX hrcv ih =>
    obtain ⟨-, -, -, hseen⟩ := receive_eq_ok.mp hrcv
    rw [List.countP_cons]
    by_cases hp : isDeliveryOf B A n (.delivered B' e.fromFpr e.msgId e.timestamp e.body) = true
    · simp only [isDeliveryOf, decide_eq_true_eq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      -- Check 6: nothing in the seen-set, so no earlier delivery.
      have h0 : evs.countP (isDeliveryOf B' e.fromFpr e.msgId) = 0 := by
        rw [List.countP_eq_zero]
        intro ev hm hev
        have hs : seenIn evs B' e.fromFpr e.msgId = true := List.any_eq_true.mpr ⟨ev, hm, hev⟩
        rw [hs] at hseen; cases hseen
      simp [h0, isDeliveryOf]
    · simpa [hp] using ih
  | send _ _ _ _ _ _ ih | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih =>
    simpa [List.countP_cons, isDeliveryOf] using ih

/-- **No replay** (§6.3): no delivery event occurs twice. -/
theorem no_replay (h : Trace bad evs) {B A : Agent} {n time t : Nat} :
    (evs.filter (· = Event.delivered B A n time t)).length ≤ 1 := by
  rw [← List.countP_eq_length_filter]
  refine Nat.le_trans (List.countP_mono_left fun ev _ hev => ?_) (deliveries_le_one h B A n)
  simp only [decide_eq_true_eq] at hev
  subst hev
  simp [isDeliveryOf]

/-! ## Both together -/

/-- **Injective agreement**: a delivery as from an honest agent matches a send of exactly that
    message to that recipient, and is the only delivery of that id from that agent. -/
theorem injective_agreement (h : Trace bad evs) {A B : Agent} {n time t : Nat}
    (hd : Event.delivered B A n time t ∈ evs) (hA : A ∉ bad) :
    Event.sent A B n time t ∈ evs ∧ evs.countP (isDeliveryOf B A n) = 1 :=
  ⟨authenticity h hd hA, Nat.le_antisymm (deliveries_le_one h B A n)
    (List.countP_pos_iff.mpr ⟨_, hd, by simp [isDeliveryOf]⟩)⟩

end LeanChat.Model
