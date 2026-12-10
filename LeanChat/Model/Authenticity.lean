import LeanChat.Model.Confidentiality

/-!
# Authenticity and no-replay (`docs/PLAN.md` §6.3, Stage 29)

For the runs of lean-chat (`Trace`, clients receiving with `Core.receive`), with the `oracle` rule
in the model (honest keys also sign anything outside chat):

* **Authenticity** (`authenticity`): when honest `B`'s client delivers id `n`, sequence number `q`,
  time `time`, body `t` as from honest `A`, then `A` sent exactly that to `B`. The envelope's signature is `A`'s chat
  signature (checks 2–4), which the attacker cannot make without `A`'s signing key; so it comes
  from `A`'s `send` (Stage 26, `chatSig_encodeEnv_parts_spies`), and the delivered fields are the
  envelope's, with `B` as recipient (check 5).
* **No replay** (`no_replay`, §6.3's form): no delivery happens twice. In fact `B` delivers message
  number `q` from `A` at most once, whatever its id, time and body (`deliveries_le_one`): each
  delivery from `A` carries the number of earlier ones (check 6, `delivered_seq_lt`), so the numbers
  never repeat.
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
theorem authenticity (h : Trace bad evs) {A B : Agent} {n q time t now : Nat}
    (hd : Event.delivered B A n q time t now ∈ evs) (hA : A ∉ bad) : Event.sent A B n q time t ∈ evs := by
  induction h with
  | nil => cases hd
  | @recv evs B' contacts X e now' hr _ hX hrcv ih =>
    simp only [List.mem_cons, Event.delivered.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | hd
    · obtain ⟨⟨k, rfl⟩, hto, -, -, -⟩ := receive_eq_ok.mp hrcv
      have hp : chatSig e.fromFpr (encodeEnv e) ∈ parts (insert (sealed B k
          (chatSig e.fromFpr (encodeEnv e))) (spies bad evs)) :=
        parts.body (parts.snd (parts.inj (mem_insert _ _)))
      -- The attacker lacks `A`'s signing key, so the signature was in the traffic already.
      have hp := fake_parts_sign hX (fun hk => hA ((priSK_analz_spies hr).mp hk)) hp
      obtain ⟨-, hm⟩ := chatSig_encodeEnv_parts_spies hr hA hp
      rw [hto] at hm
      exact List.mem_cons_of_mem _ hm
    · exact List.mem_cons_of_mem _ (ih hd)
  | send _ _ _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih hd))
  | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    exact List.mem_cons_of_mem _ (ih hd)

/-! ## No replay -/

/-- **Each delivery carries a number below the one expected now**: check 6 gives it the expected
    number, deliveries move that on by one, and skips only forward. -/
theorem delivered_seq_lt (h : Trace bad evs) {B A : Agent} {n q time t now : Nat}
    (hd : Event.delivered B A n q time t now ∈ evs) : q < nextIn evs B A := by
  induction h with
  | nil => cases hd
  | @recv evs B' contacts X e now' hr _ hX hrcv ih =>
    obtain ⟨-, -, -, -, hseq⟩ := receive_eq_ok.mp hrcv
    simp only [List.mem_cons, Event.delivered.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | hd
    · simp [nextIn, nextStep, hseq]
    · have := ih hd
      simp only [nextIn, nextStep]
      split <;> omega
  | @skip evs B' A' j hr _ hj ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    have := ih hd
    simp only [nextIn, nextStep]
    split
    · rename_i hb; obtain ⟨rfl, rfl⟩ := hb; omega
    · omega
  | send _ _ _ _ _ _ _ ih | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    simpa [nextIn, nextStep] using ih hd

/-- **`B` delivers message number `q` from `A` at most once**, whatever its id, time and body:
    check 6. -/
theorem deliveries_le_one (h : Trace bad evs) (B A : Agent) (q : Nat) :
    evs.countP (isDeliveryOf B A q) ≤ 1 := by
  induction h with
  | nil => simp
  | @recv evs B' contacts X e now' hr _ hX hrcv ih =>
    obtain ⟨-, -, -, -, hseq⟩ := receive_eq_ok.mp hrcv
    rw [List.countP_cons]
    by_cases hp : isDeliveryOf B A q (.delivered B' e.fromFpr e.msgId e.seq e.timestamp e.body now') = true
    · simp only [isDeliveryOf, decide_eq_true_eq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      -- Check 6: the number is the count of earlier deliveries, above every earlier number.
      have h0 : evs.countP (isDeliveryOf B' e.fromFpr e.seq) = 0 := by
        rw [List.countP_eq_zero]
        intro ev hm hev
        cases ev with
        | delivered b a n' q' time' t' at' =>
          simp only [isDeliveryOf, decide_eq_true_eq] at hev
          obtain ⟨rfl, rfl, rfl⟩ := hev
          have := delivered_seq_lt hr hm
          rw [← hseq] at this
          exact Nat.lt_irrefl _ this
        | _ => simp [isDeliveryOf] at hev
      simp [h0, isDeliveryOf]
    · simpa [hp] using ih
  | send _ _ _ _ _ _ _ ih | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simpa [List.countP_cons, isDeliveryOf] using ih

/-- **No replay** (§6.3): no delivery event occurs twice. -/
theorem no_replay (h : Trace bad evs) {B A : Agent} {n q time t now : Nat} :
    (evs.filter (· = Event.delivered B A n q time t now)).length ≤ 1 := by
  rw [← List.countP_eq_length_filter]
  refine Nat.le_trans (List.countP_mono_left fun ev _ hev => ?_) (deliveries_le_one h B A q)
  simp only [decide_eq_true_eq] at hev
  subst hev
  simp [isDeliveryOf]

/-! ## Both together -/

/-- **Injective agreement**: a delivery as from an honest agent matches a send of exactly that
    message to that recipient, and is the only delivery of that number from that agent. -/
theorem injective_agreement (h : Trace bad evs) {A B : Agent} {n q time t now : Nat}
    (hd : Event.delivered B A n q time t now ∈ evs) (hA : A ∉ bad) :
    Event.sent A B n q time t ∈ evs ∧ evs.countP (isDeliveryOf B A q) = 1 :=
  ⟨authenticity h hd hA, Nat.le_antisymm (deliveries_le_one h B A q)
    (List.countP_pos_iff.mpr ⟨_, hd, by simp [isDeliveryOf]⟩)⟩

/-! ## Freshness (Stage 36) -/

/-- **Freshness** (check 7): a message is delivered only at a clock reading within the window of
    its signed time, whoever signed it: at most `maxAge` after it, and not more than `maxSkew`
    before it. -/
theorem delivered_fresh (h : Trace bad evs) {B A : Agent} {n q time t now : Nat}
    (hd : Event.delivered B A n q time t now ∈ evs) : now ≤ time + maxAge ∧ time ≤ now + maxSkew := by
  induction h with
  | nil => cases hd
  | @recv evs B' contacts X e now' hr _ hX hrcv ih =>
    obtain ⟨-, -, -, hclock, -⟩ := receive_eq_ok.mp hrcv
    simp only [List.mem_cons, Event.delivered.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | hd
    · exact window_eq_timely.mp hclock
    · exact ih hd
  | send _ _ _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd; exact ih hd
  | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd; exact ih hd

/-- **Timely authenticity**: a message delivered as from an honest agent was sent by it, as it is,
    with a signed time at most `maxAge` before the receiver's clock at delivery. A message held back
    longer by the server is not delivered at all. -/
theorem delivered_within (h : Trace bad evs) {A B : Agent} {n q time t now : Nat}
    (hd : Event.delivered B A n q time t now ∈ evs) (hA : A ∉ bad) :
    Event.sent A B n q time t ∈ evs ∧ now ≤ time + maxAge :=
  ⟨authenticity h hd hA, (delivered_fresh h hd).1⟩

end LeanChat.Model
