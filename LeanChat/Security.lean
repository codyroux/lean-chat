import LeanChat.Security.Simulation
import LeanChat.Model.Rotation
import LeanChat.Model.Ordering

/-!
# The security theorems of lean-chat (`docs/PLAN.md` §6.3; read this first)

**Symbolic theorems** (`Model.*`, Stages 26–29), about every `Model.Trace`: runs of the client's own
`Core.compose` and `Core.receive` against a Dolev–Yao attacker who controls the network and the server,
holds the keys of the agents in `bad`, and has honest keys sign anything outside chat. Restated in
`Symbolic` below:
* `confidentiality`: the body of a message to an honest recipient is never learned, and no other
  client delivers it;
* `authenticity`: a message delivered as from an honest sender was sent by that sender, to that
  recipient, with that id, time and body;
* `no_replay`: no delivery happens twice.

**Concrete theorems** (this file), about runs of the concrete code on bytes (`Security.Exec`):
* `authenticity` and `confidentiality`, under `Trust.Assumptions`: through `DolevYaoSound`
  (`Security.Simulation`, proved with no assumption since Stage 53), each run in which nothing was
  forged (`NoForgery`, in `Assumptions`) has a symbolic counterpart with the same `sent` and
  `delivered` events, and the symbolic theorems carry over. Confidentiality is stated of that
  counterpart: the symbolic text standing for the body is never learned. It says nothing about the
  bytes: `NoForgery` is about what clients accept, and that the bytes reveal nothing is IND-CCA, a
  probabilistic claim this model cannot state (red-team round 2, S2). `Security.Witness` proves the
  assumptions can hold.
* `delivered_only_to`: a message an honest user sent is delivered by its recipient only, with its
  time and body (`authenticity` with `rngFresh`).
* `no_replay` and `deliveries_le_one` need **no assumption**: they follow from check 6 of the
  concrete code, given counters that count what was delivered. `accept_exec` shows the client
  provides them: `Client.accept` (what `lean-chat open`, `inbox` and `chat` run, also on held
  messages) is the `recv` step of `Exec`, as long as the client's state is intact
  (`localStateIntegrity`) and its contacts are the run's pins, by lookup (`contactsIntegrity`,
  Stage 56; `Security.Contacts` proves every contact operation keeps it).
* Persons (Stage 45, restated in Stage 56): a pin belongs to someone a key of the user pinned out of
  band, when no key on its chain (`pinChain`) was leaked (`pins_owned`, `authenticity_person`), so
  a key pinned again out of band after a suspension has the guarantee again.

`#print axioms` on each theorem here shows only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace LeanChat.Security

open LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Trust

/-! ## Symbolic theorems -/

namespace Symbolic

open LeanChat.Model

variable {bad : Set Agent} {evs : List Event}

/-- **Confidentiality** (symbolic). -/
theorem confidentiality (h : Trace bad evs) {A B : Agent} {n q time t : Nat}
    (hs : Event.sent A B n q time t ∈ evs) (hB : B ∉ bad) :
    Msg.text t ∉ analz (spies bad evs) ∧
      ∀ C a m r time' now, Event.delivered C a m r time' t now ∈ evs → C = B :=
  Model.confidentiality h hs hB

/-- **Authenticity** (symbolic). -/
theorem authenticity (h : Trace bad evs) {A B : Agent} {n q time t now : Nat}
    (hd : Event.delivered B A n q time t now ∈ evs) (hA : A ∉ bad) : Event.sent A B n q time t ∈ evs :=
  Model.authenticity h hd hA

/-- **Ordered delivery** (symbolic): from an honest sender, with no gap skipped, what `B` delivered
    from `A` is a prefix of what `A` sent to `B`. -/
theorem delivered_prefix (h : Trace bad evs) {A B : Agent} (hA : A ∉ bad)
    (hs : ∀ j, Event.skipped B A j ∉ evs) : Model.deliveredSeq evs B A <+: Model.sentSeq evs A B :=
  Model.delivered_prefix h hA hs

/-- **Ordered delivery with skips** (symbolic): from an honest sender, every number below the one
    `B` expects is a message delivered exactly as sent, or inside a gap `B`'s user skipped. -/
theorem delivered_except_skips (h : Trace bad evs) {B A : Agent} (hA : A ∉ bad) {i : Nat}
    (hi : i < Model.nextIn evs B A) :
    (∃ x ∈ Model.deliveredSeq evs B A, x.2.1 = i ∧ x ∈ Model.sentSeq evs A B) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ Event.skipped B A j :: evs₀ ∧ Model.nextIn evs₀ B A ≤ i ∧ i < j :=
  Model.delivered_except_skips h hA hi

/-- **Rotation is authentic** (symbolic, Stage 43): a rotation of honest `A`'s key that an honest
    client adopted was made by `A`. -/
theorem rotation_authentic (h : Trace bad evs) {B A A' : Agent} (hA : A ∉ bad)
    (hd : Event.adopted B A A' ∈ evs) : Event.says A .spy (rotSig A A') ∈ evs :=
  Model.rotation_authentic h hA hd

/-- **Two successors mean a leaked key** (symbolic, Stage 51): notices by `A` naming two different
    keys that the attacker can show mean `A` is bad. -/
theorem two_successors_leaked (h : Trace bad evs) {A A₁ A₂ : Agent}
    (h1 : rotSig A A₁ ∈ synth (analz (spies bad evs))) (h2 : rotSig A A₂ ∈ synth (analz (spies bad evs)))
    (hne : A₁ ≠ A₂) : A ∈ bad :=
  Model.two_successors_leaked h h1 h2 hne


/-- **No replay** (symbolic). -/
theorem no_replay (h : Trace bad evs) {B A : Agent} {n q time t now : Nat} :
    (evs.filter (· = Event.delivered B A n q time t now)).length ≤ 1 :=
  Model.no_replay h

end Symbolic

/-! ## Events on bytes -/

variable {w : World} {evs : List CEvent}

theorem mem_of_mem_obs {ev : CEvent} (h : ev ∈ evs.filterMap CEvent.obs) : ev ∈ evs := by
  obtain ⟨e, he, ho⟩ := List.mem_filterMap.mp h
  cases e <;> simp only [CEvent.obs, Option.some.injEq, reduceCtorEq] at ho <;> (subst ho; exact he)

/-- What a `says` event is observed as, if anything: a rotation. -/
theorem Concretization.obs_says {γ : Concretization} {a b : Model.Agent} {x : Model.Msg} {c : CEvent}
    (h : γ.obs (.says a b x) = some c) : ∃ f f', c = .rotated f f' := by
  unfold Concretization.obs at h
  split at h <;> try (simp_all; done)
  split at h
  · cases h; exact ⟨_, _, rfl⟩
  · cases h

theorem obs_eq_sent {γ : Concretization} {sev : Model.Event} {a b : Fpr} {n : List UInt8}
    {q time : Nat} {t : List UInt8} (h : γ.obs sev = some (.sent a b n q time t)) :
    ∃ a' b' n' t', sev = .sent a' b' n' q time t' ∧ γ.agent a' = a ∧ γ.agent b' = b ∧
      γ.nonce n' = n ∧ γ.text t' = t := by
  cases sev with
  | sent =>
    simp only [Concretization.obs, Option.some.injEq, CEvent.sent.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  | says => obtain ⟨_, _, e⟩ := Concretization.obs_says h; cases e
  | _ => simp [Concretization.obs] at h

theorem obs_eq_delivered {γ : Concretization} {sev : Model.Event} {b a : Fpr} {n : List UInt8}
    {q time now : Nat} {t : List UInt8} (h : γ.obs sev = some (.delivered b a n q time t now)) :
    ∃ b' a' n' t', sev = .delivered b' a' n' q time t' now ∧ γ.agent b' = b ∧ γ.agent a' = a ∧
      γ.nonce n' = n ∧ γ.text t' = t := by
  cases sev with
  | delivered =>
    simp only [Concretization.obs, Option.some.injEq, CEvent.delivered.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩
  | says => obtain ⟨_, _, e⟩ := Concretization.obs_says h; cases e
  | _ => simp [Concretization.obs] at h

/-- Only honest users send. -/
theorem Exec.sent_honest (h : Exec w evs) {A B : Fpr} {n : List UInt8} {q time : Nat}
    {t : List UInt8} (hs : CEvent.sent A B n q time t ∈ evs) : w.honest A := by
  induction h with
  | nil => cases hs
  | send _ hA _ _ _ _ ih =>
    simp only [List.mem_cons, CEvent.sent.injEq, reduceCtorEq, false_or] at hs
    rcases hs with ⟨rfl, -⟩ | hs
    · exact hA
    · exact ih hs
  | net _ ih | recv _ _ _ _ _ _ ih | outside _ _ _ _ _ ih | rotate _ _ _ _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    exact ih hs

/-- Two events found by an injective-valued projection are equal. -/
theorem eq_of_nodup_filterMap {α β : Type} {f : α → Option β} {x y : α} {v : β} :
    ∀ {l : List α}, (l.filterMap f).Nodup → x ∈ l → y ∈ l → f x = some v → f y = some v → x = y
  | [], _, hx, _, _, _ => by cases hx
  | a :: l, hn, hx, hy, hfx, hfy => by
    have hsub : ∀ z ∈ l, f z = some v → v ∈ l.filterMap f :=
      fun z hz hfz => List.mem_filterMap.mpr ⟨z, hz, hfz⟩
    rcases List.mem_cons.mp hx with rfl | hx₁ <;> rcases List.mem_cons.mp hy with rfl | hy₁
    · rfl
    · rw [List.filterMap_cons, hfx] at hn
      exact absurd (hsub y hy₁ hfy) (List.nodup_cons.mp hn).1
    · rw [List.filterMap_cons, hfy] at hn
      exact absurd (hsub x hx₁ hfx) (List.nodup_cons.mp hn).1
    · cases hfa : f a with
      | none =>
        rw [List.filterMap_cons, hfa] at hn
        exact eq_of_nodup_filterMap hn hx₁ hy₁ hfx hfy
      | some b =>
        rw [List.filterMap_cons, hfa] at hn
        exact eq_of_nodup_filterMap (List.nodup_cons.mp hn).2 hx₁ hy₁ hfx hfy

/-- With `rngFresh`, a sender and an id name one `sent` event. -/
theorem sent_unique (hf : Environment.rngFresh evs) {A B B' : Fpr} {n : List UInt8}
    {q q' time time' : Nat} {t t' : List UInt8}
    (h1 : CEvent.sent A B n q time t ∈ evs) (h2 : CEvent.sent A B' n q' time' t' ∈ evs) :
    B = B' ∧ q = q' ∧ time = time' ∧ t = t' := by
  have := eq_of_nodup_filterMap hf h1 h2 rfl rfl
  simp only [CEvent.sent.injEq] at this
  exact ⟨this.2.1, this.2.2.2.1, this.2.2.2.2.1, this.2.2.2.2.2⟩

/-! ## Concrete theorems under the assumptions -/

/-- **Authenticity** (concrete): a message an honest user's client delivers as from honest `A` was
    sent by `A`, to that user, with that id, sequence number, time and body. -/
theorem authenticity (asm : Assumptions w evs) (h : Exec w evs) {A B : Fpr} {n : List UInt8}
    {q time now : Nat} {t : List UInt8} (hd : CEvent.delivered B A n q time t now ∈ evs) (hA : w.honest A) :
    CEvent.sent A B n q time t ∈ evs := by
  obtain ⟨γ, sevs, htr, hc⟩ := asm.counterpart h
  have h1 : CEvent.delivered B A n q time t now ∈ sevs.filterMap γ.obs := by
    rw [← hc]; exact List.mem_filterMap.mpr ⟨_, hd, rfl⟩
  obtain ⟨sev, hsev, ho⟩ := List.mem_filterMap.mp h1
  obtain ⟨b', a', n', t', rfl, rfl, rfl, rfl, rfl⟩ := obs_eq_delivered ho
  have hs := Model.authenticity htr hsev (asm.localSecrecy _ hA)
  have h2 : CEvent.sent (γ.agent a') (γ.agent b') (γ.nonce n') q time (γ.text t') ∈
      evs.filterMap CEvent.obs := by
    rw [hc]; exact List.mem_filterMap.mpr ⟨_, hs, rfl⟩
  exact mem_of_mem_obs h2

/-- **Delivered only to the recipient** (concrete): a message honest `A` sent, with id `n`, is
    delivered as from `A` with id `n` only by its recipient, and with its number, time and body. -/
theorem delivered_only_to (asm : Assumptions w evs) (h : Exec w evs) {A B C : Fpr} {n : List UInt8}
    {q q' time time' now' : Nat} {t t' : List UInt8}
    (hs : CEvent.sent A B n q time t ∈ evs) (hd : CEvent.delivered C A n q' time' t' now' ∈ evs) :
    C = B ∧ q' = q ∧ time' = time ∧ t' = t :=
  sent_unique asm.rngFresh (authenticity asm h hd (Exec.sent_honest h hs)) hs

/-- **Confidentiality** (concrete): the run's own symbolic counterpart, its abstraction
    `abstract evs` concretized by `concretize evs` (built from the run's bytes, Stage 54), keeps
    every message to an honest recipient secret. For each such message it has a `sent` event
    standing for it, whose text the attacker never learns and which no client but the recipient's
    delivers. A statement about the counterpart, not about the bytes on the network: that the bytes
    reveal nothing is IND-CCA, which this model cannot state (red-team round 2, S2;
    `secrecy_ignores_wire`). -/
theorem confidentiality (asm : Assumptions w evs) (h : Exec w evs) :
    Model.Trace (badAgents w) (abstract evs) ∧
      evs.filterMap CEvent.obs = (abstract evs).filterMap (concretize evs).obs ∧
      ∀ A B n q time t, CEvent.sent A B n q time t ∈ evs → w.honest B →
        ∃ a b n' t', Model.Event.sent a b n' q time t' ∈ abstract evs ∧ (concretize evs).agent a = A ∧
          (concretize evs).agent b = B ∧ (concretize evs).nonce n' = n ∧ (concretize evs).text t' = t ∧
          Model.Msg.text t' ∉ Model.analz (Model.spies (badAgents w) (abstract evs)) ∧
          ∀ C a'' m r time' now, Model.Event.delivered C a'' m r time' t' now ∈ abstract evs → C = b := by
  let γ := concretize evs
  let sevs := abstract evs
  have htr : Model.Trace (γ.bad w) sevs := trace_abstract asm.localSecrecy h asm.signatureDomain asm.noForgery
  have hc : evs.filterMap CEvent.obs = sevs.filterMap γ.obs := obs_abstract evs
  refine ⟨htr, hc, fun A B n q time t hs hB => ?_⟩
  have h1 : CEvent.sent A B n q time t ∈ sevs.filterMap γ.obs := by
    rw [← hc]; exact List.mem_filterMap.mpr ⟨_, hs, rfl⟩
  obtain ⟨sev, hsev, ho⟩ := List.mem_filterMap.mp h1
  obtain ⟨a', b', n', t', rfl, rfl, rfl, rfl, rfl⟩ := obs_eq_sent ho
  exact ⟨a', b', n', t', hsev, rfl, rfl, rfl, rfl,
    Model.confidentiality htr hsev (asm.localSecrecy _ hB)⟩

/-! ## No replay, without assumptions -/

theorem nextOf_cons (ev : CEvent) (b a : Fpr) : nextOf (ev :: evs) b a = ev.nextStep b a (nextOf evs b a) :=
  rfl

/-- **Each delivery carries a number below the one expected now** (check 6 of the concrete code, with
    `Exec`'s counters; deliveries move the counter on by one, skips only forward). -/
theorem Exec.delivered_seq_lt (h : Exec w evs) {B A : Fpr} {n : List UInt8} {q time now : Nat}
    {t : List UInt8} (hd : CEvent.delivered B A n q time t now ∈ evs) : q < nextOf evs B A := by
  induction h with
  | nil => cases hd
  | @recv evs B' skB next x e now' _ _ _ _ hnext hrecv ih =>
    have hseq : e.seq = next e.fromFpr := Core.receive_in_order (S := Concrete.scheme) hrecv
    simp only [List.mem_cons, CEvent.delivered.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | hd
    · simp [nextOf, CEvent.nextStep, hseq, hnext]
    · have := ih hd
      simp only [nextOf, CEvent.nextStep]
      split <;> omega
  | @skip evs B' A' j _ _ hj ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    have := ih hd
    simp only [nextOf, CEvent.nextStep]
    split
    · rename_i hb; obtain ⟨rfl, rfl⟩ := hb; omega
    · omega
  | send _ _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    simpa [nextOf, CEvent.nextStep] using ih hd
  | net _ ih | outside _ _ _ _ _ ih | rotate _ _ _ _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    simpa [nextOf, CEvent.nextStep] using ih hd

/-- **An honest client delivers message number `q` from a sender at most once**, whatever its id,
    time and body: check 6 of the concrete code, with counters read from what was delivered. -/
theorem deliveries_le_one (h : Exec w evs) (B A : Fpr) (q : Nat) :
    evs.countP (CEvent.isDeliveryOf B A q) ≤ 1 := by
  induction h with
  | nil => simp
  | @recv evs B' skB next x e now' hr _ _ _ hnext hrecv ih =>
    have hseq : e.seq = next e.fromFpr := Core.receive_in_order (S := Concrete.scheme) hrecv
    rw [List.countP_cons]
    by_cases hp : CEvent.isDeliveryOf B A q
        (.delivered B' e.fromFpr e.msgId e.seq e.timestamp e.body now') = true
    · simp only [CEvent.isDeliveryOf, decide_eq_true_eq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      have h0 : evs.countP (CEvent.isDeliveryOf B' e.fromFpr e.seq) = 0 := by
        rw [List.countP_eq_zero]
        intro ev hm hev
        cases ev with
        | delivered b a m q' time t at' =>
          simp only [CEvent.isDeliveryOf, decide_eq_true_eq] at hev
          obtain ⟨rfl, rfl, rfl⟩ := hev
          have := Exec.delivered_seq_lt hr hm
          rw [hseq, hnext] at this
          exact Nat.lt_irrefl _ this
        | _ => simp [CEvent.isDeliveryOf] at hev
      simp [h0, CEvent.isDeliveryOf]
    · simpa [hp] using ih
  | send _ _ _ _ _ _ ih | net _ ih | outside _ _ _ _ _ ih | rotate _ _ _ _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih | skip _ _ _ ih =>
    simpa [List.countP_cons, CEvent.isDeliveryOf] using ih

/-- **No replay** (concrete): no delivery event occurs twice. -/
theorem no_replay (h : Exec w evs) {B A : Fpr} {n : List UInt8} {q time now : Nat} {t : List UInt8} :
    (evs.filter (· = CEvent.delivered B A n q time t now)).length ≤ 1 := by
  rw [← List.countP_eq_length_filter]
  refine Nat.le_trans (List.countP_mono_left fun ev _ hev => ?_) (deliveries_le_one h B A q)
  simp only [decide_eq_true_eq] at hev
  subst hev
  simp [CEvent.isDeliveryOf]

/-- **Freshness on bytes** (check 7 of the concrete code, no assumption): a message is delivered only
    at a clock reading within the window of its signed time. -/
theorem Exec.delivered_fresh (h : Exec w evs) {B A : Fpr} {n : List UInt8} {q time now : Nat}
    {t : List UInt8} (hd : CEvent.delivered B A n q time t now ∈ evs) :
    now ≤ time + maxAge ∧ time ≤ now + maxSkew := by
  induction h with
  | nil => cases hd
  | @recv evs B' skB next x e now' _ _ _ _ _ hrecv ih =>
    have hclock := Core.receive_on_time (S := Concrete.scheme) hrecv
    simp only [List.mem_cons, CEvent.delivered.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | hd
    · exact window_eq_timely.mp hclock
    · exact ih hd
  | send _ _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd; exact ih hd
  | net _ ih | outside _ _ _ _ _ ih | rotate _ _ _ _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd; exact ih hd

/-- **Timely authenticity** (concrete): a message an honest user's client delivers as from honest
    `A` was sent by `A`, as it is, with a signed time at most `maxAge` before the receiver's clock
    when it delivered it. -/
theorem delivered_within (asm : Assumptions w evs) (h : Exec w evs) {A B : Fpr} {n : List UInt8}
    {q time now : Nat} {t : List UInt8} (hd : CEvent.delivered B A n q time t now ∈ evs)
    (hA : w.honest A) : CEvent.sent A B n q time t ∈ evs ∧ now ≤ time + maxAge :=
  ⟨authenticity asm h hd hA, (Exec.delivered_fresh h hd).1⟩

/-! ## Ordered delivery on bytes (Stage 34) -/

theorem CEvent.sentBy_eq_some {A B : Fpr} {ev : CEvent} {x : Item} :
    ev.sentBy A B = some x ↔ ∃ n q time t, ev = .sent A B n q time t ∧ x = (n, q, time, t) := by
  cases ev with
  | sent a b n q time t =>
    simp only [CEvent.sentBy, CEvent.sent.injEq]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨n, q, time, t, by simp, rfl⟩
      · rintro ⟨n', q', time', t', ⟨-, -, rfl, rfl, rfl, rfl⟩, rfl⟩; rfl
    · rename_i h
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      rintro _ _ _ _ ⟨rfl, rfl, -⟩; exact absurd ⟨rfl, rfl⟩ h
  | _ => simp [CEvent.sentBy]

theorem CEvent.deliveredFrom_eq_some {B A : Fpr} {ev : CEvent} {x : Item} :
    ev.deliveredFrom B A = some x ↔
      ∃ n q time t now, ev = .delivered B A n q time t now ∧ x = (n, q, time, t) := by
  cases ev with
  | delivered b a n q time t now =>
    simp only [CEvent.deliveredFrom, CEvent.delivered.injEq]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨n, q, time, t, now, by simp, rfl⟩
      · rintro ⟨n', q', time', t', now', ⟨-, -, rfl, rfl, rfl, rfl, -⟩, rfl⟩; rfl
    · rename_i h
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      rintro _ _ _ _ _ ⟨rfl, rfl, -⟩; exact absurd ⟨rfl, rfl⟩ h
  | _ => simp [CEvent.deliveredFrom]

theorem mem_sentSeq {A B : Fpr} {x : Item} :
    x ∈ sentSeq evs A B ↔ ∃ n q time t, x = (n, q, time, t) ∧ CEvent.sent A B n q time t ∈ evs := by
  simp only [sentSeq, List.mem_filterMap, List.mem_reverse, CEvent.sentBy_eq_some]
  constructor
  · rintro ⟨ev, hm, n, q, time, t, rfl, rfl⟩; exact ⟨n, q, time, t, rfl, hm⟩
  · rintro ⟨n, q, time, t, rfl, hm⟩; exact ⟨_, hm, n, q, time, t, rfl, rfl⟩

theorem mem_deliveredSeq {B A : Fpr} {x : Item} :
    x ∈ deliveredSeq evs B A ↔
      ∃ n q time t now, x = (n, q, time, t) ∧ CEvent.delivered B A n q time t now ∈ evs := by
  simp only [deliveredSeq, List.mem_filterMap, List.mem_reverse, CEvent.deliveredFrom_eq_some]
  constructor
  · rintro ⟨ev, hm, n, q, time, t, now, rfl, rfl⟩; exact ⟨n, q, time, t, now, rfl, hm⟩
  · rintro ⟨n, q, time, t, now, rfl, hm⟩; exact ⟨_, hm, n, q, time, t, now, rfl, rfl⟩

theorem sentSeq_cons (ev : CEvent) (A B : Fpr) :
    sentSeq (ev :: evs) A B = sentSeq evs A B ++ (ev.sentBy A B).toList := by
  cases h : ev.sentBy A B <;> simp [sentSeq, h]

theorem deliveredSeq_cons (ev : CEvent) (B A : Fpr) :
    deliveredSeq (ev :: evs) B A = deliveredSeq evs B A ++ (ev.deliveredFrom B A).toList := by
  cases h : ev.deliveredFrom B A <;> simp [deliveredSeq, h]

/-- **An honest sender numbers its messages to each recipient 0, 1, 2, …** (the `send` step). -/
theorem Exec.sent_numbered (h : Exec w evs) (A B : Fpr) :
    (sentSeq evs A B).map (·.2.1) = List.range (sentSeq evs A B).length := by
  induction h with
  | nil => rfl
  | @send evs A' B' skA pkB id seq time rnd body x _ _ _ _ hq _ ih =>
    rw [sentSeq_cons, sentSeq_cons]
    simp only [CEvent.sentBy]
    by_cases hab : A' = A ∧ B' = B
    · obtain ⟨rfl, rfl⟩ := hab
      simp [ih, List.range_succ, hq, sentCount]
    · simp [hab, ih]
  | rotate _ _ _ _ _ _ _ _ ih =>
    rw [sentSeq_cons, sentSeq_cons]; simpa [CEvent.sentBy] using ih
  | net _ ih | recv _ _ _ _ _ _ ih | outside _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih | skip _ _ _ ih =>
    rw [sentSeq_cons]; simpa [CEvent.sentBy] using ih

/-- **The numbers a client delivers from a sender strictly increase** (check 6; no assumption). -/
theorem Exec.delivered_increasing (h : Exec w evs) (B A : Fpr) :
    ((deliveredSeq evs B A).map (·.2.1)).Pairwise (· < ·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @recv evs B' skB next x e now' hr _ _ _ hnext hrecv ih =>
    have hseq : e.seq = next e.fromFpr := Core.receive_in_order (S := Concrete.scheme) hrecv
    rw [deliveredSeq_cons]
    simp only [CEvent.deliveredFrom]
    by_cases hb : B' = B ∧ e.fromFpr = A
    · obtain ⟨rfl, rfl⟩ := hb
      simp only [and_self, ↓reduceIte, Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      obtain ⟨n, q, time, t, now, rfl, hm⟩ := mem_deliveredSeq.mp hy
      rw [hseq, hnext]
      exact Exec.delivered_seq_lt hr hm
    · simpa [hb] using ih
  | send _ _ _ _ _ _ ih =>
    rw [deliveredSeq_cons, deliveredSeq_cons]; simpa [CEvent.deliveredFrom] using ih
  | rotate _ _ _ _ _ _ _ _ ih =>
    rw [deliveredSeq_cons, deliveredSeq_cons]; simpa [CEvent.deliveredFrom] using ih
  | net _ ih | outside _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih | skip _ _ _ ih =>
    rw [deliveredSeq_cons]; simpa [CEvent.deliveredFrom] using ih

/-- Without skips, the number a client expects from a sender is how many it delivered. -/
theorem nextOf_eq_length {B A : Fpr} :
    ∀ {evs : List CEvent}, (∀ j, CEvent.skipped B A j ∉ evs) →
      nextOf evs B A = (deliveredSeq evs B A).length
  | [], _ => rfl
  | ev :: evs, hs => by
    have ih := nextOf_eq_length (evs := evs) (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    rw [nextOf_cons, deliveredSeq_cons, List.length_append, ← ih]
    cases ev with
    | delivered b a n q time t now =>
      simp only [CEvent.nextStep, CEvent.deliveredFrom]
      split <;> simp
    | skipped b a j =>
      simp only [CEvent.nextStep, CEvent.deliveredFrom, Option.toList_none, List.length_nil, Nat.add_zero]
      split
      · rename_i hb; obtain ⟨rfl, rfl⟩ := hb; exact absurd (List.mem_cons_self ..) (hs j)
      · rfl
    | _ => simp [CEvent.nextStep, CEvent.deliveredFrom]

/-- Without skips, the numbers a client delivers from a sender are 0, 1, 2, …, in order. -/
theorem Exec.delivered_numbered (h : Exec w evs) {B A : Fpr} (hs : ∀ j, CEvent.skipped B A j ∉ evs) :
    (deliveredSeq evs B A).map (·.2.1) = List.range (deliveredSeq evs B A).length := by
  induction h with
  | nil => rfl
  | @recv evs B' skB next x e now' hr _ _ _ hnext hrecv ih =>
    have hs' : ∀ j, CEvent.skipped B A j ∉ evs := fun j hj => hs j (List.mem_cons_of_mem _ hj)
    have hseq : e.seq = next e.fromFpr := Core.receive_in_order (S := Concrete.scheme) hrecv
    rw [deliveredSeq_cons]
    simp only [CEvent.deliveredFrom]
    by_cases hb : B' = B ∧ e.fromFpr = A
    · obtain ⟨rfl, rfl⟩ := hb
      simp [ih hs', List.range_succ, hseq, hnext, nextOf_eq_length hs']
    · simpa [hb] using ih hs'
  | send _ _ _ _ _ _ ih =>
    rw [deliveredSeq_cons, deliveredSeq_cons]
    simpa [CEvent.deliveredFrom] using
      ih (fun j hj => hs j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  | rotate _ _ _ _ _ _ _ _ ih =>
    rw [deliveredSeq_cons, deliveredSeq_cons]
    simpa [CEvent.deliveredFrom] using
      ih (fun j hj => hs j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  | net _ ih | outside _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih | skip _ _ _ ih =>
    rw [deliveredSeq_cons]
    simpa [CEvent.deliveredFrom] using ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))

/-- From an honest sender, each message a client delivers is one that sender sent it, as it is. -/
theorem delivered_mem_sent (asm : Assumptions w evs) (h : Exec w evs) {B A : Fpr} (hA : w.honest A)
    {x : Item} (hx : x ∈ deliveredSeq evs B A) : x ∈ sentSeq evs A B := by
  obtain ⟨n, q, time, t, now, rfl, hm⟩ := mem_deliveredSeq.mp hx
  exact mem_sentSeq.mpr ⟨n, q, time, t, rfl, authenticity asm h hm hA⟩

/-- **Ordered delivery on bytes**: from an honest sender, with no gap skipped, what `B`'s client
    delivered from `A` is a prefix of what `A`'s client sent to `B`: the same messages, in the same
    order, none missing in between, none added. -/
theorem delivered_prefix (asm : Assumptions w evs) (h : Exec w evs) {A B : Fpr} (hA : w.honest A)
    (hs : ∀ j, CEvent.skipped B A j ∉ evs) : deliveredSeq evs B A <+: sentSeq evs A B :=
  Model.prefix_of_numbered (Exec.delivered_numbered h hs) (Exec.sent_numbered h A B)
    (fun _ hx => delivered_mem_sent asm h hA hx)

/-- **Every number below the one expected is accounted for** (no assumption): a message delivered
    from that sender with that number, or a gap the user skipped. -/
theorem Exec.delivered_or_skipped (h : Exec w evs) {B A : Fpr} {i : Nat} (hi : i < nextOf evs B A) :
    (∃ x ∈ deliveredSeq evs B A, x.2.1 = i) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ CEvent.skipped B A j :: evs₀ ∧ nextOf evs₀ B A ≤ i ∧ i < j := by
  have lift : ∀ (ev : CEvent) (evs : List CEvent),
      ((∃ x ∈ deliveredSeq evs B A, x.2.1 = i) ∨
        ∃ j evs₁ evs₀, evs = evs₁ ++ CEvent.skipped B A j :: evs₀ ∧ nextOf evs₀ B A ≤ i ∧ i < j) →
      ((∃ x ∈ deliveredSeq (ev :: evs) B A, x.2.1 = i) ∨
        ∃ j evs₁ evs₀, ev :: evs = evs₁ ++ CEvent.skipped B A j :: evs₀ ∧ nextOf evs₀ B A ≤ i ∧ i < j) := by
    rintro ev evs (⟨x, hx, hq⟩ | ⟨j, evs₁, evs₀, rfl, h1, h2⟩)
    · exact .inl ⟨x, by rw [deliveredSeq_cons]; exact List.mem_append_left _ hx, hq⟩
    · exact .inr ⟨j, ev :: evs₁, evs₀, rfl, h1, h2⟩
  induction h with
  | nil => simp [nextOf] at hi
  | @recv evs B' skB next x e now' hr _ _ _ hnext hrecv ih =>
    have hseq : e.seq = next e.fromFpr := Core.receive_in_order (S := Concrete.scheme) hrecv
    simp only [nextOf_cons, CEvent.nextStep] at hi
    by_cases hb : B' = B ∧ e.fromFpr = A
    · obtain ⟨rfl, rfl⟩ := hb
      simp only [and_self, ↓reduceIte] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact lift _ _ (ih hi)
      · refine .inl ⟨(e.msgId, e.seq, e.timestamp, e.body), ?_, by simp [hseq, hnext]⟩
        rw [deliveredSeq_cons]; simp [CEvent.deliveredFrom]
    · simp only [hb, ↓reduceIte] at hi
      exact lift _ _ (ih hi)
  | @skip evs B' A' j hr _ hj ih =>
    simp only [nextOf_cons, CEvent.nextStep] at hi
    by_cases hb : B' = B ∧ A' = A
    · obtain ⟨rfl, rfl⟩ := hb
      simp only [and_self, ↓reduceIte] at hi
      by_cases hlt : i < nextOf evs B' A'
      · exact lift _ _ (ih hlt)
      · exact .inr ⟨j, [], evs, rfl, by omega, hi⟩
    · simp only [hb, ↓reduceIte] at hi
      exact lift _ _ (ih hi)
  | send _ _ _ _ _ _ ih =>
    simp only [nextOf_cons, CEvent.nextStep] at hi
    exact lift _ _ (lift _ _ (ih hi))
  | rotate _ _ _ _ _ _ _ _ ih =>
    simp only [nextOf_cons, CEvent.nextStep] at hi
    exact lift _ _ (lift _ _ (ih hi))
  | net _ ih | outside _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih =>
    simp only [nextOf_cons, CEvent.nextStep] at hi
    exact lift _ _ (ih hi)

/-- **Ordered delivery with skips, on bytes**: from an honest sender, every number below the one
    `B`'s client expects is a message it delivered, exactly as `A` sent it to `B`, or inside a gap
    `B`'s user skipped. -/
theorem delivered_except_skips (asm : Assumptions w evs) (h : Exec w evs) {B A : Fpr} (hA : w.honest A)
    {i : Nat} (hi : i < nextOf evs B A) :
    (∃ x ∈ deliveredSeq evs B A, x.2.1 = i ∧ x ∈ sentSeq evs A B) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ CEvent.skipped B A j :: evs₀ ∧ nextOf evs₀ B A ≤ i ∧ i < j := by
  rcases Exec.delivered_or_skipped h hi with ⟨x, hx, hq⟩ | hskip
  · exact .inl ⟨x, hx, hq, delivered_mem_sent asm h hA hx⟩
  · exact .inr hskip

/-! ## Pins in the run (Stage 44) -/

/-- **Every pin is the key of its fingerprint**: the out-of-band pins by `keyBinding` (initial, or
    pinned during the run, Stage 56), the adopted ones because `adopt` pins a key of the deployment;
    a user's own rotation carries the old key's pins, genuine already. -/
theorem Exec.pins_genuine (kb : Environment.keyBinding w evs) (h : Exec w evs) {b f : Fpr}
    {k : OpenPGP.KeyBlock} (hm : (f, k) ∈ pinsOf w evs b) : ∃ sk, w.secretKey f = some sk ∧ sk.pub = k := by
  induction h generalizing b with
  | nil => exact kb b f k (.inl hm)
  | @adopt evs B A A' kA skA' m r _ _ _ hsk' _ _ ih =>
    simp only [pinsOf, CEvent.pinStep] at hm
    split at hm
    · rcases List.mem_append.mp hm with hm | hm
      · exact ih (Environment.keyBinding_tail kb) (List.mem_filter.mp hm).1
      · simp only [World.pin, hsk', List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact ⟨_, hsk', rfl⟩
    · exact ih (Environment.keyBinding_tail kb) hm
  | unpin _ _ ih =>
    simp only [pinsOf, CEvent.pinStep] at hm
    split at hm
    · exact ih (Environment.keyBinding_tail kb) (List.mem_filter.mp hm).1
    · exact ih (Environment.keyBinding_tail kb) hm
  | @pin evs B f' k' _ _ ih =>
    simp only [pinsOf, CEvent.pinStep] at hm
    split at hm
    · rename_i hb
      subst hb
      rcases List.mem_append.mp hm with hm | hm
      · exact ih (Environment.keyBinding_tail kb) (List.mem_filter.mp hm).1
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl⟩ := hm
        exact kb _ _ _ (.inr (List.mem_cons_self ..))
    · exact ih (Environment.keyBinding_tail kb) hm
  | rotate _ _ _ _ _ _ _ _ ih =>
    simp only [pinsOf, CEvent.pinStep] at hm
    split at hm
    · exact ih (Environment.keyBinding_tail (Environment.keyBinding_tail kb)) hm
    · exact ih (Environment.keyBinding_tail (Environment.keyBinding_tail kb)) hm
  | send _ _ _ _ _ _ ih =>
    exact ih (Environment.keyBinding_tail (Environment.keyBinding_tail kb)) (by simpa [pinsOf, CEvent.pinStep] using hm)
  | net _ ih | recv _ _ _ _ _ _ ih | outside _ _ _ _ _ ih | skip _ _ _ ih =>
    exact ih (Environment.keyBinding_tail kb) (by simpa [pinsOf, CEvent.pinStep] using hm)

theorem Contacts.lookup_eq_none {cs : Contacts} {a : Fpr} :
    cs.lookup a = none ↔ ∀ p ∈ cs, p.1 ≠ a := by
  simp [Contacts.lookup, List.find?_eq_none]

/-- What `Concrete.receive` accepts is from a pinned key (check 2). -/
theorem receive_pinned {me : OpenPGP.SecretKeyBlock} {cs : Contacts} {now : Nat} {next : Fpr → Nat}
    {x : List UInt8} {e : ByteEnvelope} (h : Concrete.receive me cs now next x = .ok e) :
    (cs.lookup e.fromFpr).isSome := by
  obtain ⟨ha, _, _⟩ := Core.receive_eq_ok_iff_authenticate.mp h
  obtain ⟨_, c, _, _, hcon, _⟩ := Core.authenticate_eq_ok.mp ha
  rw [hcon]; rfl

/-- **A client delivers only from keys it has pinned at that point.** -/
theorem Exec.delivered_pinned (h : Exec w evs) {B A : Fpr} {n : List UInt8} {q time now : Nat}
    {t : List UInt8} {l : List CEvent} (hs : CEvent.delivered B A n q time t now :: l <:+ evs) :
    ((pinsOf w l B).lookup A).isSome := by
  induction h with
  | nil => exact absurd hs.length_le (by simp)
  | @recv evs B' skB next x e now' _ _ _ _ _ hrecv ih =>
    rcases List.suffix_cons_iff.mp hs with e' | hs
    · simp only [List.cons.injEq, CEvent.delivered.injEq] at e'
      obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := e'
      exact receive_pinned hrecv
    · exact ih hs
  | net _ ih | outside _ _ _ _ _ ih | skip _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih =>
    rcases List.suffix_cons_iff.mp hs with e' | hs
    · simp at e'
    · exact ih hs
  | send _ _ _ _ _ _ ih | rotate _ _ _ _ _ _ _ _ ih =>
    rcases List.suffix_cons_iff.mp hs with e' | hs
    · simp at e'
    rcases List.suffix_cons_iff.mp hs with e' | hs
    · simp at e'
    · exact ih hs

/-- A pin removed stays removed, unless the run pins that key again: by an adoption, an
    out-of-band pin, or a rotation of another of the user's keys into `b` (Stage 56). -/
theorem pinsOf_lookup_none {b a : Fpr} :
    ∀ (later : List CEvent) {l : List CEvent}, (pinsOf w l b).lookup a = none →
      (∀ a₀, CEvent.adopted b a₀ a ∉ later) → (∀ k, CEvent.pinned b a k ∉ later) →
      (∀ a₀, CEvent.rotated a₀ b ∉ later) → (pinsOf w (later ++ l) b).lookup a = none
  | [], _, h, _, _, _ => h
  | ev :: later, l, h, hre, hpin, hrot => by
    have ih := pinsOf_lookup_none later h (fun a₀ hm => hre a₀ (List.mem_cons_of_mem _ hm))
      (fun k hm => hpin k (List.mem_cons_of_mem _ hm)) (fun a₀ hm => hrot a₀ (List.mem_cons_of_mem _ hm))
    rw [Contacts.lookup_eq_none] at ih ⊢
    intro p hp
    simp only [List.cons_append, pinsOf] at hp
    cases ev with
    | adopted b' a₀ a' =>
      simp only [CEvent.pinStep] at hp
      split at hp
      · rename_i hb
        subst hb
        rcases List.mem_append.mp hp with hp | hp
        · exact ih p (List.mem_filter.mp hp).1
        · have ha' : a' ≠ a := fun e => hre a₀ (by rw [e]; exact List.mem_cons_self ..)
          unfold World.pin at hp
          split at hp
          · simp only [List.mem_singleton] at hp; subst hp; exact ha'
          · cases hp
      · exact ih p hp
    | unpinned b' a₀ =>
      simp only [CEvent.pinStep] at hp
      split at hp
      · exact ih p (List.mem_filter.mp hp).1
      · exact ih p hp
    | pinned b' f k =>
      simp only [CEvent.pinStep] at hp
      split at hp
      · rename_i hb
        subst hb
        rcases List.mem_append.mp hp with hp | hp
        · exact ih p (List.mem_filter.mp hp).1
        · simp only [List.mem_singleton] at hp
          subst hp
          exact fun e => hpin k (by rw [← e]; exact List.mem_cons_self ..)
      · exact ih p hp
    | rotated a₀ a' =>
      simp only [CEvent.pinStep] at hp
      split at hp
      · rename_i hb
        subst hb
        exact absurd (List.mem_cons_self ..) (hrot a₀)
      · exact ih p hp
    | _ => exact ih p hp

/-- After an unpin or an adoption away from `a`, `b` has no pin for `a`. -/
theorem pinsOf_lookup_removed {b a : Fpr} {ev : CEvent} (l : List CEvent)
    (hev : ev = CEvent.unpinned b a ∨ ∃ a', ev = CEvent.adopted b a a' ∧ a' ≠ a) :
    (pinsOf w (ev :: l) b).lookup a = none := by
  rw [Contacts.lookup_eq_none]
  intro p hp
  rcases hev with rfl | ⟨a', rfl, ha'⟩
  · simp only [pinsOf, CEvent.pinStep, ↓reduceIte, List.mem_filter, bne_iff_ne, ne_eq] at hp
    exact hp.2
  · simp only [pinsOf, CEvent.pinStep, ↓reduceIte, List.mem_append, List.mem_filter, bne_iff_ne,
      ne_eq, Bool.and_eq_true] at hp
    rcases hp with hp | hp
    · exact hp.2.1
    · unfold World.pin at hp
      split at hp
      · simp only [List.mem_singleton] at hp; subst hp; exact ha'
      · cases hp

/-- **No delivery after a revocation is recorded, or a rotation adopted** (no assumption): once
    honest `B`'s client has unpinned `A` (a revocation recorded, a suspension, a contact removed),
    or moved its pin of `A` to a successor, it delivers nothing as from `A`, whatever time it is
    signed with, until a later adoption or out-of-band pin pins `A` again (or another key of the user
    rotates into `B`, carrying its pins). -/
theorem no_delivery_after_unpin {later : List CEvent} {ev : CEvent} (h : Exec w (later ++ ev :: evs))
    {B A : Fpr}
    (hev : ev = CEvent.unpinned B A ∨ ∃ A', ev = CEvent.adopted B A A' ∧ A' ≠ A)
    (hre : ∀ A₀, CEvent.adopted B A₀ A ∉ later) (hpin : ∀ k, CEvent.pinned B A k ∉ later)
    (hrot : ∀ A₀, CEvent.rotated A₀ B ∉ later) {n : List UInt8} {q time now : Nat} {t : List UInt8} :
    CEvent.delivered B A n q time t now ∉ later := by
  intro hd
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hd
  have hp := Exec.delivered_pinned h (B := B) (A := A) (n := n) (q := q) (time := time) (now := now)
    (t := t) (l := l2 ++ ev :: evs) ⟨l1, by simp only [List.append_assoc, List.cons_append]⟩
  have hnone := pinsOf_lookup_none (w := w) l2 (pinsOf_lookup_removed evs hev)
    (fun a₀ hm => hre a₀ (by simp [hm])) (fun k hm => hpin k (by simp [hm]))
    (fun a₀ hm => hrot a₀ (by simp [hm]))
  rw [hnone] at hp
  cases hp

/-! ## The client is the `recv` and `skip` steps -/

/-- The `delivered` event of honest `B`'s client showing `d`, its clock reading `now`. -/
def deliveredEvent (B : Fpr) (now : Nat) (d : Client.Delivered) : CEvent :=
  .delivered B d.env.fromFpr d.env.msgId d.env.seq d.env.timestamp d.env.body now

/-- The events of honest `B`'s client accepting the bytes `x` and showing `d`, newest first: the
    attacker hands `x` over (`net`), then `B` delivers (`recv`, Stage 53). -/
def recvEvents (B : Fpr) (now : Nat) (x : List UInt8) (d : Client.Delivered) : List CEvent :=
  [deliveredEvent B now d, .wire x]

/-- The bytes and the message of each delivered one among released messages, in order. -/
def deliveredWires (l : List Client.Released) : List (List UInt8 × Client.Delivered) :=
  l.filterMap fun
    | .delivered h d => some (h.wire, d)
    | .rejected .. => none

/-- The events of the released messages delivered, newest first. -/
def releasedEvents (B : Fpr) (now : Nat) (l : List Client.Released) : List CEvent :=
  (deliveredWires l).reverse.flatMap fun p => recvEvents B now p.1 p.2

@[simp] theorem releasedEvents_nil (B : Fpr) (now : Nat) : releasedEvents B now [] = [] := rfl

@[simp] theorem releasedEvents_delivered (B : Fpr) (now : Nat) (h : Client.Held) (d : Client.Delivered)
    (l : List Client.Released) :
    releasedEvents B now (.delivered h d :: l) = releasedEvents B now l ++ recvEvents B now h.wire d := by
  simp [releasedEvents, deliveredWires]

@[simp] theorem releasedEvents_rejected (B : Fpr) (now : Nat) (h : Client.Held) (r : Rejection)
    (l : List Client.Released) :
    releasedEvents B now (.rejected h r :: l) = releasedEvents B now l := by
  simp [releasedEvents, deliveredWires]

/-- A state with the same inbox and archived counters has the same counters. -/
theorem integrity_congr {B : Fpr} {st st' : Client.State} (hin : st'.inbox = st.inbox)
    (har : st'.archived = st.archived) (hint : Environment.localStateIntegrity evs B st) :
    Environment.localStateIntegrity evs B st' :=
  fun a => (Client.State.next_congr hin har B a).trans (hint a)

/-- `Concrete.receive` depends on its contacts only by lookup (D42). -/
theorem receive_congr {cs cs' : Contacts} (h : ∀ f, cs.lookup f = cs'.lookup f)
    {me : OpenPGP.SecretKeyBlock} {now : Nat} {next : Fpr → Nat} {x : List UInt8} :
    Concrete.receive me cs now next x = Concrete.receive me cs' now next x := by
  unfold Concrete.receive
  rw [show cs.lookup = cs'.lookup from funext h]

/-- **`Client.accept` is the `recv` step of `Exec`**: a message the client delivers with `B`'s key,
    from a state whose counters for `B` are the run's (`localStateIntegrity`: the inbox records what
    this key delivered and skipped), extends the run by a `recv`, and the new state's counters for
    `B` are again the run's. The step is two events: the attacker hands the bytes over, then `B`
    delivers. -/
theorem accept_exec (h : Exec w evs) {B : Fpr} {skB : OpenPGP.SecretKeyBlock}
    {contacts : List Client.Contact} {now : Nat} {st : Client.State} {x : List UInt8}
    {d : Client.Delivered}
    (hB : w.honest B) (hsk : w.secretKey B = some skB) (hc : Environment.contactsIntegrity w evs B contacts)
    (hint : Environment.localStateIntegrity evs B st)
    (hacc : (Client.accept skB contacts now st x).2 = .delivered d) :
    Exec w (recvEvents B now x d ++ evs) ∧
      Environment.localStateIntegrity (recvEvents B now x d ++ evs) B
        (Client.accept skB contacts now st x).1 := by
  obtain ⟨hrecv, hin, -, hto⟩ := Client.accept_delivered hacc
  have hfB : fingerprint skB.pub = B := w.named B skB hsk
  rw [receive_congr hc.2, hfB] at hrecv
  rw [hfB] at hto
  have hseq : d.env.seq = st.next B d.env.fromFpr := Core.receive_in_order (S := Concrete.scheme) hrecv
  refine ⟨Exec.recv (Exec.net h) rfl hB hsk hint hrecv, fun a => ?_⟩
  simp only [recvEvents, deliveredEvent, List.cons_append, List.nil_append, Client.State.next, hin,
    Client.accept_archived, Client.nextAfter_append, Client.Entry.stream,
    Client.Entry.fromFpr, Client.Entry.toFpr, hto, Client.Entry.next, nextOf_cons, CEvent.nextStep,
    Prod.mk.injEq, and_true, true_and]
  have ha := hint a
  simp only [Client.State.next] at ha hseq
  split <;> simp_all

/-- **A profile with several keys** (D26, Stage 47): a message the client delivers with one of the
    profile's keys `B`, from a state whose counters are the run's for every key of the profile,
    extends the run by the bytes and a `recv`, and the new state's counters are again the run's for
    every key. One state serves the current key and the former ones (`Client.accept_next_other`). -/
theorem accept_exec_keys (h : Exec w evs) {keys : List Fpr} {B : Fpr} {skB : OpenPGP.SecretKeyBlock}
    {contacts : List Client.Contact} {now : Nat} {st : Client.State} {x : List UInt8}
    {d : Client.Delivered} (hBk : B ∈ keys)
    (hB : w.honest B) (hsk : w.secretKey B = some skB) (hc : Environment.contactsIntegrity w evs B contacts)
    (hint : ∀ B' ∈ keys, Environment.localStateIntegrity evs B' st)
    (hacc : (Client.accept skB contacts now st x).2 = .delivered d) :
    Exec w (recvEvents B now x d ++ evs) ∧
      ∀ B' ∈ keys, Environment.localStateIntegrity (recvEvents B now x d ++ evs) B'
        (Client.accept skB contacts now st x).1 := by
  obtain ⟨hex, hintB⟩ := accept_exec h hB hsk hc (hint B hBk) hacc
  refine ⟨hex, fun B' hB' a => ?_⟩
  by_cases hBB : B' = B
  · subst hBB; exact hintB a
  · have hfB : fingerprint skB.pub = B := w.named B skB hsk
    rw [Client.accept_next_other (by rw [hfB]; exact hBB) a, hint B' hB' a]
    simp [recvEvents, deliveredEvent, nextOf_cons, CEvent.nextStep, Ne.symm hBB]

/-- **`Client.release` is a sequence of `recv` steps** (D27): the held messages it delivers with
    `B`'s key extend the run by their bytes and one `recv` each, in order, and the counters stay the
    run's for every key of the profile. -/
theorem release_exec {keys : List Fpr} {B : Fpr} {skB : OpenPGP.SecretKeyBlock}
    {contacts : List Client.Contact} {now : Nat}
    (hBk : B ∈ keys) (hB : w.honest B) (hsk : w.secretKey B = some skB) :
    ∀ (fuel : Nat) (st : Client.State) (evs : List CEvent), Exec w evs →
      Environment.contactsIntegrity w evs B contacts →
      (∀ B' ∈ keys, Environment.localStateIntegrity evs B' st) →
      Exec w (releasedEvents B now (Client.release skB contacts now fuel st).2 ++ evs) ∧
      ∀ B' ∈ keys, Environment.localStateIntegrity
        (releasedEvents B now (Client.release skB contacts now fuel st).2 ++ evs) B'
        (Client.release skB contacts now fuel st).1
  | 0, st, evs, h, _, hint => by
    simp only [Client.release, releasedEvents_nil, List.nil_append]
    exact ⟨h, hint⟩
  | fuel + 1, st, evs, h, hc, hint => by
    unfold Client.release
    split
    · simp only [releasedEvents_nil, List.nil_append]
      exact ⟨h, fun B' hB' => integrity_congr rfl rfl (hint B' hB')⟩
    · rename_i h0 _
      have hint0 : ∀ B' ∈ keys, Environment.localStateIntegrity evs B' { st with held := st.held.erase h0 } :=
        fun B' hB' => integrity_congr rfl rfl (hint B' hB')
      have hnd : ∀ st' dec, Client.accept skB contacts now { st with held := st.held.erase h0 } h0.wire = (st', dec) →
          (∀ d, dec ≠ .delivered d) →
          ∀ B' ∈ keys, Environment.localStateIntegrity evs B' st' := by
        intro st' dec hr hne B' hB'
        have hin := Client.accept_inbox_of_not_delivered (me := skB) (contacts := contacts) (now := now)
          (st := { st with held := st.held.erase h0 }) (w := h0.wire) (by rw [hr]; exact hne)
        have har := Client.accept_archived skB contacts now { st with held := st.held.erase h0 } h0.wire
        rw [hr] at hin har
        exact integrity_congr hin har (hint0 B' hB')
      generalize hr : Client.accept skB contacts now { st with held := st.held.erase h0 } h0.wire = r
      obtain ⟨st', dec⟩ := r
      cases dec with
      | delivered d =>
        have hacc : (Client.accept skB contacts now { st with held := st.held.erase h0 } h0.wire).2 =
            .delivered d := by rw [hr]
        obtain ⟨hex, hint'⟩ := accept_exec_keys h hBk hB hsk hc hint0 hacc
        rw [hr] at hint'
        have hc' : Environment.contactsIntegrity w (recvEvents B now h0.wire d ++ evs) B contacts := hc
        obtain ⟨ih1, ih2⟩ := release_exec hBk hB hsk fuel st' _ hex hc' hint'
        simp only [releasedEvents_delivered, List.append_assoc] at ih1 ih2 ⊢
        exact ⟨ih1, ih2⟩
      | held _ n m =>
        obtain ⟨ih1, ih2⟩ := release_exec hBk hB hsk fuel st' evs h hc (hnd _ _ hr (by simp))
        simp only [releasedEvents_rejected] at ih1 ih2 ⊢
        exact ⟨ih1, ih2⟩
      | rejected x =>
        obtain ⟨ih1, ih2⟩ := release_exec hBk hB hsk fuel st' evs h hc (hnd _ _ hr (by simp))
        simp only [releasedEvents_rejected] at ih1 ih2 ⊢
        exact ⟨ih1, ih2⟩

/-- **The deployed receiving step, with all of a profile's keys** (D26, D27, Stage 47):
    `Client.receiveOne` with one of the profile's keys `B` (what `inbox`, `open` and `chat` run for
    every message, with the current key or a former one, in any interleaving) extends the run by the
    bytes and one `recv` for each message it shows, in the order shown, and keeps the counters the
    run's for every key of the profile. -/
theorem receiveOne_exec (h : Exec w evs) {keys : List Fpr} {B : Fpr} {skB : OpenPGP.SecretKeyBlock}
    {contacts : List Client.Contact} {now : Nat} {st : Client.State} {x : List UInt8}
    (hBk : B ∈ keys) (hB : w.honest B) (hsk : w.secretKey B = some skB)
    (hc : Environment.contactsIntegrity w evs B contacts)
    (hint : ∀ B' ∈ keys, Environment.localStateIntegrity evs B' st) :
    Exec w (releasedEvents B now (Client.receiveOne skB contacts now st x).2.2 ++
        ((Client.receiveOne skB contacts now st x).2.1.shown.reverse.flatMap (recvEvents B now x)) ++ evs) ∧
      ∀ B' ∈ keys, Environment.localStateIntegrity
        (releasedEvents B now (Client.receiveOne skB contacts now st x).2.2 ++
          ((Client.receiveOne skB contacts now st x).2.1.shown.reverse.flatMap (recvEvents B now x)) ++ evs)
        B' (Client.receiveOne skB contacts now st x).1 := by
  unfold Client.receiveOne
  generalize hr : Client.accept skB contacts now st x = r
  obtain ⟨st1, dec⟩ := r
  cases dec with
  | delivered d =>
    have hacc : (Client.accept skB contacts now st x).2 = .delivered d := by rw [hr]
    obtain ⟨hex, hint'⟩ := accept_exec_keys h hBk hB hsk hc hint hacc
    rw [hr] at hint'
    obtain ⟨ih1, ih2⟩ := release_exec (contacts := contacts) (now := now) hBk hB hsk st1.held.length st1 _ hex hc hint'
    simp only [Client.Decision.shown, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at ih1 ih2 ⊢
    exact ⟨ih1, ih2⟩
  | held _ n m | rejected _ =>
    have hin := Client.accept_inbox_of_not_delivered (me := skB) (contacts := contacts) (now := now)
      (st := st) (w := x) (by rw [hr]; simp)
    have har := Client.accept_archived skB contacts now st x
    rw [hr] at hin har
    obtain ⟨ih1, ih2⟩ := release_exec (contacts := contacts) (now := now) hBk hB hsk st1.held.length st1 evs h hc
      (fun B' hB' => integrity_congr hin har (hint B' hB'))
    simp only [Client.Decision.shown, List.reverse_nil, List.flatMap_nil, List.append_nil] at ih1 ih2 ⊢
    exact ⟨ih1, ih2⟩

/-- **`Client.State.skipGap` is the `skip` step of `Exec`**: a gap the client's user accepts in a
    stream to key `B`, from a state whose counters for `B` are the run's, extends the run by a `skip`
    to the lowest held number, and the new state's counters for `B` are again the run's. -/
theorem skip_exec (h : Exec w evs) {B : Fpr} {contacts : List Client.Contact} {st st' : Client.State}
    {f : Fpr} {a j : Nat} (hB : w.honest B) (hint : Environment.localStateIntegrity evs B st)
    (hs : st.skipGap contacts B f = some (st', a, j)) :
    Exec w (.skipped B f j :: evs) ∧ Environment.localStateIntegrity (.skipped B f j :: evs) B st' := by
  obtain ⟨rfl, hlt, hin, -, -, -, har⟩ := Client.skipGap_eq_some hs
  refine ⟨Exec.skip h hB (by rw [← hint f]; exact hlt), fun a' => ?_⟩
  simp only [Client.State.next, hin, har, Client.nextAfter_append, Client.Entry.stream, Client.Entry.fromFpr,
    Client.Entry.toFpr, Client.Entry.next, nextOf_cons, CEvent.nextStep, Prod.mk.injEq, and_true, true_and]
  have ha := hint a'
  simp only [Client.State.next] at ha
  split <;> simp_all

/-- **`lean-chat skip` with all of a profile's keys** (Stage 47): `Client.skip` with one of the
    profile's keys `B` (the gap, then the held messages released after it) extends the run by the
    `skip` and then the bytes and a `recv` for each message it shows, and keeps the counters the
    run's for every key of the profile. -/
theorem skipRelease_exec (h : Exec w evs) {keys : List Fpr} {B : Fpr} {skB : OpenPGP.SecretKeyBlock}
    {contacts : List Client.Contact} {now : Nat} {st : Client.State} {f : Fpr}
    {r : Client.State × (Nat × Nat) × List Client.Released}
    (hBk : B ∈ keys) (hB : w.honest B) (hsk : w.secretKey B = some skB)
    (hc : Environment.contactsIntegrity w evs B contacts)
    (hint : ∀ B' ∈ keys, Environment.localStateIntegrity evs B' st)
    (hs : Client.skip skB contacts now st f = some r) :
    Exec w (releasedEvents B now r.2.2 ++ .skipped B f r.2.1.2 :: evs) ∧
      ∀ B' ∈ keys, Environment.localStateIntegrity
        (releasedEvents B now r.2.2 ++ .skipped B f r.2.1.2 :: evs) B' r.1 := by
  have hfB : fingerprint skB.pub = B := w.named B skB hsk
  unfold Client.skip at hs
  split at hs
  · rename_i st' a j hg
    cases hs
    rw [hfB] at hg
    obtain ⟨hex, hintB⟩ := skip_exec h hB (hint B hBk) hg
    have hint' : ∀ B' ∈ keys, Environment.localStateIntegrity (.skipped B f j :: evs) B' st' := by
      intro B' hB' a'
      by_cases hBB : B' = B
      · subst hBB; exact hintB a'
      · rw [Client.skipGap_next_other hg hBB a', hint B' hB' a']
        simp [nextOf_cons, CEvent.nextStep, Ne.symm hBB]
    exact release_exec (contacts := contacts) (now := now) hBk hB hsk st'.held.length st' _ hex hc hint'
  · cases hs

/-- **`Client.State.prepareSend` is the `send` step of `Exec`**: a message the client composes, from
    a state whose sent counters are the run's (`sendStateIntegrity`: `sent.json` records what this
    user sent), extends the run by a `send` with the number the run requires, and the new state's
    counters are again the run's. -/
theorem send_exec (h : Exec w evs) {A : Fpr} {skA : OpenPGP.SecretKeyBlock} {c : Client.Contact}
    {st st' : Client.State} {o : Client.Outgoing} {x id : List UInt8} {time : Nat}
    {rnd : OpenPGP.EncryptionRandomness} {body : List UInt8}
    (hA : w.honest A) (hsk : w.secretKey A = some skA)
    {contacts : List Client.Contact} (hci : Environment.contactsIntegrity w evs A contacts)
    (hcl : (Client.pinned contacts).lookup c.fingerprint = some c.key)
    (hint : Environment.sendStateIntegrity evs A st)
    (hp : st.prepareSend skA c id time rnd body = .ok (st', o, x)) :
    Exec w (.wire x :: .sent A c.fingerprint id o.seq time body :: evs) ∧
      Environment.sendStateIntegrity (.wire x :: .sent A c.fingerprint id o.seq time body :: evs) A st' := by
  obtain ⟨hw, hseq, hsent⟩ := Client.prepareSend_eq_ok hp
  rw [hseq]
  have hc : (pinsOf w evs A).lookup c.fingerprint = some c.key := (hci.2 c.fingerprint) ▸ hcl
  refine ⟨Exec.send h hA hsk hc (hint _) hw, fun b => ?_⟩
  have hb := hint b
  simp only [Client.State.nextSent, sentCount] at hb ⊢
  rw [hsent, sentSeq_cons, sentSeq_cons]
  simp only [Client.State.recordSent, Counters.get_set, CEvent.sentBy, true_and]
  by_cases hcb : b = c.fingerprint
  · subst hcb; simp [hb]
  · have : ¬ c.fingerprint = b := fun e => hcb e.symm
    simp [hcb, this, hb]

/-- **Archiving is invisible to the run** (D12): the archived state's counters are the same, so
    `localStateIntegrity` still holds and no event is needed. -/
theorem archive_integrity {B : Fpr} {st : Client.State} (hint : Environment.localStateIntegrity evs B st)
    (n : Nat) : Environment.localStateIntegrity evs B (st.archive n).1 := fun a => by
  rw [Client.archive_next]; exact hint a

/-! ## Persons (Stage 45) -/

/-- **An honest rotation stays with its owner** (no assumption): honest users rotate only to keys
    they own. -/
theorem Exec.rotated_owner (h : Exec w evs) {A A' : Fpr} (hr : CEvent.rotated A A' ∈ evs) :
    w.owner A' = w.owner A := by
  induction h with
  | nil => cases hr
  | @rotate evs A₀ A₁ skA skA' time m _ _ _ _ _ ho _ _ ih =>
    simp only [List.mem_cons, CEvent.rotated.injEq, reduceCtorEq, false_or] at hr
    rcases hr with ⟨rfl, rfl⟩ | hr
    · exact ho
    · exact ih hr
  | send _ _ _ _ _ _ ih | net _ ih | recv _ _ _ _ _ _ ih | outside _ _ _ _ _ ih | skip _ _ _ ih
  | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hr
    exact ih hr

theorem obs_eq_adopted {γ : Concretization} {sev : Model.Event} {b a a' : Fpr}
    (h : γ.obs sev = some (.adopted b a a')) :
    ∃ b₀ a₀ a₀', sev = .adopted b₀ a₀ a₀' ∧ γ.agent b₀ = b ∧ γ.agent a₀ = a ∧ γ.agent a₀' = a' := by
  cases sev with
  | adopted =>
    simp only [Concretization.obs, Option.some.injEq, CEvent.adopted.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩
  | says => obtain ⟨_, _, e⟩ := Concretization.obs_says h; cases e
  | _ => simp [Concretization.obs] at h

/-- **Rotation is authentic** (concrete): if an honest client adopted the rotation of `A` to `A'`,
    and `A`'s key is not leaked, then `A`'s key made that rotation. -/
theorem rotation_authentic (asm : Assumptions w evs) (h : Exec w evs) {B A A' : Fpr}
    (hd : CEvent.adopted B A A' ∈ evs) (hA : ¬ w.leaked A) : CEvent.rotated A A' ∈ evs := by
  obtain ⟨γ, sevs, htr, hc⟩ := asm.counterpart h
  have h1 : CEvent.adopted B A A' ∈ sevs.filterMap γ.obs := by
    rw [← hc]; exact List.mem_filterMap.mpr ⟨_, hd, rfl⟩
  obtain ⟨sev, hsev, ho⟩ := List.mem_filterMap.mp h1
  obtain ⟨b, a, a', rfl, rfl, rfl, rfl⟩ := obs_eq_adopted ho
  have hs := Model.rotation_authentic htr hA hsev
  have h2 : CEvent.rotated (γ.agent a) (γ.agent a') ∈ evs.filterMap CEvent.obs := by
    rw [hc]; exact List.mem_filterMap.mpr ⟨_, hs, by simp [Concretization.obs, Model.rotSig]⟩
  exact mem_of_mem_obs h2

/-- **An honest key names one successor** (no assumption, Stage 51): two rotations of `A` in a run
    name the same key. -/
theorem Exec.rotated_unique (h : Exec w evs) {A A₁ A₂ : Fpr} (h1 : CEvent.rotated A A₁ ∈ evs)
    (h2 : CEvent.rotated A A₂ ∈ evs) : A₁ = A₂ := by
  induction h with
  | nil => cases h1
  | rotate _ _ _ _ _ _ _ hone ih =>
    simp only [List.mem_cons, CEvent.rotated.injEq, reduceCtorEq, false_or] at h1 h2
    rcases h1 with ⟨e1, f1⟩ | o1 <;> rcases h2 with ⟨e2, f2⟩ | o2
    · exact f1.trans f2.symm
    · subst e1; exact f1.trans (hone _ o2).symm
    · subst e2; exact (hone _ o1).trans f2.symm
    · exact ih o1 o2
  | send _ _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h1 h2
    exact ih h1 h2
  | net _ ih | recv _ _ _ _ _ _ ih | outside _ _ _ _ _ ih | skip _ _ _ ih | adopt _ _ _ _ _ _ ih
  | unpin _ _ ih | pin _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at h1 h2
    exact ih h1 h2

/-- **Two successors mean a leaked key** (concrete, Stage 51, D31): if honest clients adopted
    rotations of `A` to two different keys, `A`'s key is leaked. A client that moved from `A` and is
    then shown another notice from `A`, naming another key, holds that evidence (`applyRotation`
    suspends the contact, `Client.applyRotation_conflict`). -/
theorem two_successors_leaked (asm : Assumptions w evs) (h : Exec w evs) {B₁ B₂ A A₁ A₂ : Fpr}
    (h1 : CEvent.adopted B₁ A A₁ ∈ evs) (h2 : CEvent.adopted B₂ A A₂ ∈ evs) (hne : A₁ ≠ A₂) :
    w.leaked A :=
  Classical.byContradiction fun hA =>
    hne (Exec.rotated_unique h (rotation_authentic asm h h1 hA) (rotation_authentic asm h h2 hA))

theorem Contacts.mem_of_lookup {l : Contacts} {a : Fpr} {k : OpenPGP.KeyBlock} (h : l.lookup a = some k) :
    (a, k) ∈ l := by
  unfold Contacts.lookup at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have ha : p.1 = a := beq_iff_eq.mp (List.find?_some (p := fun x : List UInt8 × OpenPGP.KeyBlock => x.fst == a) hp)
  rw [← ha]
  exact List.mem_of_find?_eq_some hp

/-- **`b`'s pin of `f` belongs to someone pinned out of band** (Stage 56): a key of `b`'s owner
    (`b`, or a key `b`'s owner rotated from) pinned some key `f₀` out of band, initially or during
    `l`, and `f` has the owner of `f₀`. -/
def PinOwned (w : World) (l : List CEvent) (b f : Fpr) : Prop :=
  ∃ b₀ f₀ k₀, w.owner b₀ = w.owner b ∧ PinnedOutOfBand w l b₀ f₀ k₀ ∧ w.owner f = w.owner f₀

theorem PinOwned.cons {l : List CEvent} {b f : Fpr} (ev : CEvent) (h : PinOwned w l b f) :
    PinOwned w (ev :: l) b f := by
  obtain ⟨b₀, f₀, k₀, hb, ho, hf⟩ := h
  exact ⟨b₀, f₀, k₀, hb, ho.imp id (List.mem_cons_of_mem _), hf⟩

/-- Every pin of the run `l` whose chain holds no leaked key belongs to someone pinned out of band. -/
def PinsOwned (w : World) (l : List CEvent) : Prop :=
  ∀ b f k, (f, k) ∈ pinsOf w l b → (∀ a ∈ pinChain l b f, ¬ w.leaked a) → PinOwned w l b f

/-- What a step needs for `PinsOwned` to carry over: an adoption from an unleaked key stays with its
    owner, and the adopted key was pinned; a rotation stays with its owner. -/
def PinSide (w : World) (l : List CEvent) : CEvent → Prop
  | .adopted b a a' => (∃ k, (a, k) ∈ pinsOf w l b) ∧ (¬ w.leaked a → w.owner a' = w.owner a)
  | .rotated a a' => w.owner a' = w.owner a
  | _ => True

/-- **One step keeps pins owned.** -/
theorem PinsOwned.cons {l : List CEvent} {ev : CEvent} (h : PinsOwned w l) (hs : PinSide w l ev) :
    PinsOwned w (ev :: l) := by
  intro b f k hm hch
  cases ev with
  | adopted B A A' =>
    obtain ⟨⟨kA, hkA⟩, hrot⟩ := hs
    simp only [pinsOf, CEvent.pinStep] at hm
    simp only [pinChain] at hch
    split at hm
    · rename_i hb
      subst hb
      rcases List.mem_append.mp hm with hm | hm
      · have hm' := List.mem_filter.mp hm
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hm'
        have hf : ¬ (A' = f) := fun e => hm'.2.2 e.symm
        simp only [true_and, hf, ↓reduceIte] at hch
        exact (h B f k hm'.1 hch).cons _
      · unfold World.pin at hm
        split at hm
        · simp only [List.mem_singleton, Prod.mk.injEq] at hm
          obtain ⟨rfl, -⟩ := hm
          simp only [and_self, ↓reduceIte, List.mem_cons, forall_eq_or_imp] at hch
          obtain ⟨b₀, f₀, k₀, hb₀, ho, hf₀⟩ := h B A kA hkA hch.2
          exact ⟨b₀, f₀, k₀, hb₀, ho.imp id (List.mem_cons_of_mem _), (hrot hch.1).trans hf₀⟩
        · cases hm
    · rename_i hb
      have hc : ¬ (B = b ∧ A' = f) := fun e => hb e.1
      simp only [hc, ↓reduceIte] at hch
      exact (h b f k hm hch).cons _
  | unpinned B A =>
    simp only [pinsOf, CEvent.pinStep] at hm
    simp only [pinChain] at hch
    split at hm
    · exact (h b f k (List.mem_filter.mp hm).1 hch).cons _
    · exact (h b f k hm hch).cons _
  | pinned B f' k' =>
    simp only [pinsOf, CEvent.pinStep] at hm
    by_cases hb : B = b
    · simp only [hb, ↓reduceIte] at hm
      rcases List.mem_append.mp hm with hm | hm
      · have hm' := List.mem_filter.mp hm
        simp only [bne_iff_ne, ne_eq] at hm'
        have e : pinChain (.pinned B f' k' :: l) b f = pinChain l b f := by
          have hc : ¬ (B = b ∧ f' = f) := fun e => hm'.2 e.2.symm
          simp only [pinChain, hc, ↓reduceIte]
        rw [e] at hch
        exact (h b f k hm'.1 hch).cons _
      · simp only [List.mem_singleton, Prod.mk.injEq] at hm
        obtain ⟨hf, hk⟩ := hm
        refine ⟨b, f, k, rfl, .inr ?_, rfl⟩
        rw [← hb, hf, hk]
        exact List.mem_cons_self ..
    · simp only [hb, ↓reduceIte] at hm
      have e : pinChain (.pinned B f' k' :: l) b f = pinChain l b f := by
        have hc : ¬ (B = b ∧ f' = f) := fun e => hb e.1
        simp only [pinChain, hc, ↓reduceIte]
      rw [e] at hch
      exact (h b f k hm hch).cons _
  | rotated A A' =>
    simp only [pinsOf, CEvent.pinStep] at hm
    simp only [pinChain] at hch
    split at hm
    · rename_i hb
      subst hb
      simp only [↓reduceIte] at hch
      obtain ⟨b₀, f₀, k₀, hb₀, ho, hf₀⟩ := h A f k hm hch
      exact ⟨b₀, f₀, k₀, hb₀.trans hs.symm, ho.imp id (List.mem_cons_of_mem _), hf₀⟩
    · rename_i hb
      simp only [hb, ↓reduceIte] at hch
      exact (h b f k hm hch).cons _
  | wire | outside | sent | delivered | skipped =>
    exact (h b f k (by simpa [pinsOf, CEvent.pinStep] using hm) (by simpa [pinChain] using hch)).cons _

/-- Pins stay owned, at every point of a run, as long as every adoption from an unleaked key stayed
    with its owner. -/
theorem Exec.pins_owned_of (h : Exec w evs)
    (hrot : ∀ b A A', CEvent.adopted b A A' ∈ evs → ¬ w.leaked A → w.owner A' = w.owner A) :
    ∀ l, l <:+ evs → PinsOwned w l := by
  induction h with
  | nil =>
    intro l hl
    rw [List.suffix_nil.mp hl]
    exact fun b f k hm _ => ⟨b, f, k, rfl, .inl hm, rfl⟩
  | @adopt evs B A A' kA skA' m r _ _ hpin _ _ _ ih =>
    have ih' := ih fun b A₀ A₀' hm => hrot b A₀ A₀' (List.mem_cons_of_mem _ hm)
    intro l hl
    rcases List.suffix_cons_iff.mp hl with rfl | hl
    · exact (ih' evs (List.suffix_refl _)).cons
        ⟨⟨kA, Contacts.mem_of_lookup hpin⟩, hrot B A A' (List.mem_cons_self ..)⟩
    · exact ih' _ hl
  | @rotate evs A A' skA skA' time m _ _ _ _ _ ho _ _ ih =>
    have ih' := ih fun b A₀ A₀' hm => hrot b A₀ A₀' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    intro l hl
    have h1 := (ih' evs (List.suffix_refl _)).cons (ev := .rotated A A') ho
    rcases List.suffix_cons_iff.mp hl with rfl | hl
    · exact h1.cons (ev := .wire m.serialize) trivial
    rcases List.suffix_cons_iff.mp hl with rfl | hl
    · exact h1
    · exact ih' _ hl
  | @send evs A B skA pkB id seq time rnd body x _ _ _ _ _ _ ih =>
    have ih' := ih fun b A₀ A₀' hm => hrot b A₀ A₀' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
    intro l hl
    have h1 := (ih' _ (List.suffix_refl _)).cons (ev := .sent A B id seq time body) trivial
    rcases List.suffix_cons_iff.mp hl with rfl | hl
    · exact h1.cons (ev := .wire x) trivial
    rcases List.suffix_cons_iff.mp hl with rfl | hl
    · exact h1
    · exact ih' _ hl
  | net _ ih | recv _ _ _ _ _ _ ih | outside _ _ _ _ _ ih | skip _ _ _ ih | unpin _ _ ih | pin _ _ ih =>
    have ih' := ih fun b A₀ A₀' hm => hrot b A₀ A₀' (List.mem_cons_of_mem _ hm)
    intro l hl
    rcases List.suffix_cons_iff.mp hl with rfl | hl
    · exact (ih' _ (List.suffix_refl _)).cons trivial
    · exact ih' _ hl

/-- **Pins belong to the people pinned out of band** (under the assumptions, Stage 56): at every
    point `l` of the run, a key `b` has pinned under `f`, whose chain (`pinChain`: the keys it was
    adopted from, back to its out-of-band pin) holds no leaked key, is owned by someone a key of
    `b`'s owner pinned out of band. A pin made out of band again (after a suspension, D23) has an
    empty chain: what came before it does not matter. -/
theorem pins_owned (asm : Assumptions w evs) (h : Exec w evs) {l : List CEvent} (hl : l <:+ evs)
    {b f : Fpr} {k : OpenPGP.KeyBlock} (hm : (f, k) ∈ pinsOf w l b)
    (hnl : ∀ a ∈ pinChain l b f, ¬ w.leaked a) : PinOwned w l b f :=
  Exec.pins_owned_of h
    (fun _ _ _ hm hA => Exec.rotated_owner h (rotation_authentic asm h hm hA)) l hl b f k hm hnl

/-- **Authenticity per person** (concrete): a message an honest user's client delivers as from
    honest `A`, after the run `l`, was sent by `A`, to that user, as it is; and `A`'s key belongs
    to someone the user pinned out of band, as long as no key on the chain of the user's pin of `A`
    at that point was leaked (Stage 56: not every adoption in the run, so a pin made again out of
    band, after a suspension, restores the guarantee). -/
theorem authenticity_person (asm : Assumptions w evs) (h : Exec w evs) {A B : Fpr} {n : List UInt8}
    {q time now : Nat} {t : List UInt8} {l : List CEvent}
    (hd : CEvent.delivered B A n q time t now :: l <:+ evs) (hA : w.honest A)
    (hnl : ∀ a ∈ pinChain l B A, ¬ w.leaked a) :
    CEvent.sent A B n q time t ∈ evs ∧
      ∃ b₀ f₀ k₀, w.owner b₀ = w.owner B ∧ PinnedOutOfBand w l b₀ f₀ k₀ ∧ w.owner A = w.owner f₀ := by
  refine ⟨authenticity asm h (hd.subset (List.mem_cons_self ..)) hA, ?_⟩
  have hp := Exec.delivered_pinned h hd
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hp
  exact pins_owned asm h ((List.suffix_cons _ _).trans hd) (Contacts.mem_of_lookup hk) hnl

end LeanChat.Security
