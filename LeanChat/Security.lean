import LeanChat.Trust.Assumptions
import LeanChat.Model.Authenticity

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
* `authenticity` and `confidentiality`, under `Trust.Assumptions`: through `DolevYaoSound`, each
  run has a symbolic counterpart with the same `sent` and `delivered` events, and the symbolic
  theorems carry over. Confidentiality is stated of that counterpart: the symbolic text standing
  for the body is never learned. What that means about bytes is what `DolevYaoSound` asserts.
* `delivered_only_to`: a message an honest user sent is delivered by its recipient only, with its
  time and body (`authenticity` with `rngFresh`).
* `no_replay` and `deliveries_le_one` need **no assumption**: they follow from check 6 of the
  concrete code, given a seen-set holding everything delivered. `accept_exec` shows the client
  provides one: `Client.accept` (what `lean-chat open`, `inbox` and `chat` run) is the `recv` step of
  `Exec`, as long as the client's state is intact (`localStateIntegrity`).

`#print axioms` on each theorem here shows only `propext`, `Classical.choice` and `Quot.sound`.
-/

namespace LeanChat.Security

open LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Trust

/-! ## Symbolic theorems -/

namespace Symbolic

open LeanChat.Model

variable {bad : Set Agent} {evs : List Event}

/-- **Confidentiality** (symbolic). -/
theorem confidentiality (h : Trace bad evs) {A B : Agent} {n time t : Nat}
    (hs : Event.sent A B n time t ∈ evs) (hB : B ∉ bad) :
    Msg.text t ∉ analz (spies bad evs) ∧ ∀ C a m time', Event.delivered C a m time' t ∈ evs → C = B :=
  Model.confidentiality h hs hB

/-- **Authenticity** (symbolic). -/
theorem authenticity (h : Trace bad evs) {A B : Agent} {n time t : Nat}
    (hd : Event.delivered B A n time t ∈ evs) (hA : A ∉ bad) : Event.sent A B n time t ∈ evs :=
  Model.authenticity h hd hA

/-- **No replay** (symbolic). -/
theorem no_replay (h : Trace bad evs) {B A : Agent} {n time t : Nat} :
    (evs.filter (· = Event.delivered B A n time t)).length ≤ 1 :=
  Model.no_replay h

end Symbolic

/-! ## Events on bytes -/

variable {w : World} {evs : List CEvent}

theorem mem_of_mem_obs {ev : CEvent} (h : ev ∈ evs.filterMap CEvent.obs) : ev ∈ evs := by
  obtain ⟨e, he, ho⟩ := List.mem_filterMap.mp h
  cases e <;> simp only [CEvent.obs, Option.some.injEq, reduceCtorEq] at ho <;> (subst ho; exact he)

theorem obs_eq_sent {γ : Concretization} {sev : Model.Event} {a b : Fpr} {n : List UInt8}
    {time : Nat} {t : List UInt8} (h : γ.obs sev = some (.sent a b n time t)) :
    ∃ a' b' n' t', sev = .sent a' b' n' time t' ∧ γ.agent a' = a ∧ γ.agent b' = b ∧
      γ.nonce n' = n ∧ γ.text t' = t := by
  cases sev <;> simp only [Concretization.obs, Option.some.injEq, reduceCtorEq, CEvent.sent.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem obs_eq_delivered {γ : Concretization} {sev : Model.Event} {b a : Fpr} {n : List UInt8}
    {time : Nat} {t : List UInt8} (h : γ.obs sev = some (.delivered b a n time t)) :
    ∃ b' a' n' t', sev = .delivered b' a' n' time t' ∧ γ.agent b' = b ∧ γ.agent a' = a ∧
      γ.nonce n' = n ∧ γ.text t' = t := by
  cases sev <;> simp only [Concretization.obs, Option.some.injEq, reduceCtorEq,
    CEvent.delivered.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

/-- Only honest users send. -/
theorem Exec.sent_honest (h : Exec w evs) {A B : Fpr} {n : List UInt8} {time : Nat} {t : List UInt8}
    (hs : CEvent.sent A B n time t ∈ evs) : w.honest A := by
  induction h with
  | nil => cases hs
  | send _ hA _ _ _ ih =>
    simp only [List.mem_cons, CEvent.sent.injEq, reduceCtorEq, false_or] at hs
    rcases hs with ⟨rfl, -⟩ | hs
    · exact hA
    · exact ih hs
  | net _ ih | recv _ _ _ _ _ ih | outside _ _ _ _ _ ih =>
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
    {time time' : Nat} {t t' : List UInt8}
    (h1 : CEvent.sent A B n time t ∈ evs) (h2 : CEvent.sent A B' n time' t' ∈ evs) :
    B = B' ∧ time = time' ∧ t = t' := by
  have := eq_of_nodup_filterMap hf h1 h2 rfl rfl
  simp only [CEvent.sent.injEq] at this
  exact ⟨this.2.1, this.2.2.2.1, this.2.2.2.2⟩

/-! ## Concrete theorems under the assumptions -/

/-- **Authenticity** (concrete): a message an honest user's client delivers as from honest `A` was
    sent by `A`, to that user, with that id, time and body. -/
theorem authenticity (asm : Assumptions w evs) (h : Exec w evs) {A B : Fpr} {n : List UInt8}
    {time : Nat} {t : List UInt8} (hd : CEvent.delivered B A n time t ∈ evs) (hA : w.honest A) :
    CEvent.sent A B n time t ∈ evs := by
  obtain ⟨γ, sevs, htr, hc⟩ :=
    asm.dolevYao w evs asm.keyBinding asm.localSecrecy asm.signatureDomain h
  have h1 : CEvent.delivered B A n time t ∈ sevs.filterMap γ.obs := by
    rw [← hc]; exact List.mem_filterMap.mpr ⟨_, hd, rfl⟩
  obtain ⟨sev, hsev, ho⟩ := List.mem_filterMap.mp h1
  obtain ⟨b', a', n', t', rfl, rfl, rfl, rfl, rfl⟩ := obs_eq_delivered ho
  have hs := Model.authenticity htr hsev (asm.localSecrecy _ hA)
  have h2 : CEvent.sent (γ.agent a') (γ.agent b') (γ.nonce n') time (γ.text t') ∈
      evs.filterMap CEvent.obs := by
    rw [hc]; exact List.mem_filterMap.mpr ⟨_, hs, rfl⟩
  exact mem_of_mem_obs h2

/-- **Delivered only to the recipient** (concrete): a message honest `A` sent, with id `n`, is
    delivered as from `A` with id `n` only by its recipient, and with its time and body. -/
theorem delivered_only_to (asm : Assumptions w evs) (h : Exec w evs) {A B C : Fpr} {n : List UInt8}
    {time time' : Nat} {t t' : List UInt8}
    (hs : CEvent.sent A B n time t ∈ evs) (hd : CEvent.delivered C A n time' t' ∈ evs) :
    C = B ∧ time' = time ∧ t' = t := by
  have := sent_unique asm.rngFresh (authenticity asm h hd (Exec.sent_honest h hs)) hs
  exact ⟨this.1, this.2.1, this.2.2⟩

/-- **Confidentiality** (concrete): the run's symbolic counterpart keeps every message to an honest
    recipient secret. For each such message it has a `sent` event standing for it, whose text the
    attacker never learns and which no client but the recipient's delivers. -/
theorem confidentiality (asm : Assumptions w evs) (h : Exec w evs) :
    ∃ (γ : Concretization) (sevs : List Model.Event),
      Model.Trace (γ.bad w) sevs ∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs ∧
      ∀ A B n time t, CEvent.sent A B n time t ∈ evs → w.honest B →
        ∃ a b n' t', Model.Event.sent a b n' time t' ∈ sevs ∧ γ.agent a = A ∧ γ.agent b = B ∧
          γ.nonce n' = n ∧ γ.text t' = t ∧
          Model.Msg.text t' ∉ Model.analz (Model.spies (γ.bad w) sevs) ∧
          ∀ C a'' m time', Model.Event.delivered C a'' m time' t' ∈ sevs → C = b := by
  obtain ⟨γ, sevs, htr, hc⟩ :=
    asm.dolevYao w evs asm.keyBinding asm.localSecrecy asm.signatureDomain h
  refine ⟨γ, sevs, htr, hc, fun A B n time t hs hB => ?_⟩
  have h1 : CEvent.sent A B n time t ∈ sevs.filterMap γ.obs := by
    rw [← hc]; exact List.mem_filterMap.mpr ⟨_, hs, rfl⟩
  obtain ⟨sev, hsev, ho⟩ := List.mem_filterMap.mp h1
  obtain ⟨a', b', n', t', rfl, rfl, rfl, rfl, rfl⟩ := obs_eq_sent ho
  exact ⟨a', b', n', t', hsev, rfl, rfl, rfl, rfl,
    Model.confidentiality htr hsev (asm.localSecrecy _ hB)⟩

/-! ## No replay, without assumptions -/

/-- **An honest client delivers an id from a sender at most once**, whatever the time and body:
    check 6 of the concrete code, with a seen-set holding everything delivered. -/
theorem deliveries_le_one (h : Exec w evs) (B A : Fpr) (n : List UInt8) :
    evs.countP (CEvent.isDeliveryOf B A n) ≤ 1 := by
  induction h with
  | nil => simp
  | @recv evs B' skB seen x e _ _ _ hcover hrecv ih =>
    have hseen := Client.receive_not_seen' hrecv
    rw [List.countP_cons]
    by_cases hp : CEvent.isDeliveryOf B A n
        (.delivered B' e.fromFpr e.msgId e.timestamp e.body) = true
    · simp only [CEvent.isDeliveryOf, decide_eq_true_eq] at hp
      obtain ⟨rfl, rfl, rfl⟩ := hp
      have h0 : evs.countP (CEvent.isDeliveryOf B' e.fromFpr e.msgId) = 0 := by
        rw [List.countP_eq_zero]
        intro ev hm hev
        cases ev with
        | delivered b a m time t =>
          simp only [CEvent.isDeliveryOf, decide_eq_true_eq] at hev
          obtain ⟨rfl, rfl, rfl⟩ := hev
          have := hcover _ _ ⟨time, t, hm⟩
          rw [this] at hseen; cases hseen
        | _ => simp [CEvent.isDeliveryOf] at hev
      simp [h0, CEvent.isDeliveryOf]
    · simpa [hp] using ih
  | send _ _ _ _ _ ih | net _ ih | outside _ _ _ _ _ ih =>
    simpa [List.countP_cons, CEvent.isDeliveryOf] using ih

/-- **No replay** (concrete): no delivery event occurs twice. -/
theorem no_replay (h : Exec w evs) {B A : Fpr} {n : List UInt8} {time : Nat} {t : List UInt8} :
    (evs.filter (· = CEvent.delivered B A n time t)).length ≤ 1 := by
  rw [← List.countP_eq_length_filter]
  refine Nat.le_trans (List.countP_mono_left fun ev _ hev => ?_) (deliveries_le_one h B A n)
  simp only [decide_eq_true_eq] at hev
  subst hev
  simp [CEvent.isDeliveryOf]

/-! ## The client is the `recv` step -/

theorem accept_inbox {me : OpenPGP.SecretKeyBlock} {contacts : List Client.Contact}
    {st : Client.State} {x : List UInt8} {d : Client.Delivered}
    (h : (Client.accept me contacts st x).2 = .delivered d) :
    (Client.accept me contacts st x).1.inbox = st.inbox ++ [d] := by
  unfold Client.accept at h ⊢
  split at h
  · cases h; rfl
  · cases h

/-- **`Client.accept` is the `recv` step of `Exec`**: a message the client delivers, from a state
    that records what this user delivered (`localStateIntegrity`) and holds the invariant the store
    checks (`State.Inv`), extends the run by a `recv`, and the new state again records everything. -/
theorem accept_exec (h : Exec w evs) {B : Fpr} {skB : OpenPGP.SecretKeyBlock}
    {contacts : List Client.Contact} {st : Client.State} {x : List UInt8} {d : Client.Delivered}
    (hB : w.honest B) (hsk : w.secretKey B = some skB) (hc : Client.pinned contacts = w.contacts B)
    (hi : st.Inv) (hint : Environment.localStateIntegrity evs B st)
    (hacc : (Client.accept skB contacts st x).2 = .delivered d) :
    Exec w (.delivered B d.env.fromFpr d.env.msgId d.env.timestamp d.env.body :: evs) ∧
      Environment.localStateIntegrity
        (.delivered B d.env.fromFpr d.env.msgId d.env.timestamp d.env.body :: evs) B
        (Client.accept skB contacts st x).1 := by
  obtain ⟨hrecv, -⟩ := Client.accept_delivered hacc
  rw [hc] at hrecv
  have hcover : ∀ A n, Delivered evs B A n → st.seen.contains A n = true := by
    intro A n hdel
    obtain ⟨d', hd', rfl, rfl⟩ := hint A n hdel
    exact hi d' hd'
  refine ⟨Exec.recv h hB hsk hcover hrecv, ?_⟩
  rintro a n ⟨time, t, hm⟩
  rw [accept_inbox hacc]
  rcases List.mem_cons.mp hm with e | hm
  · simp only [CEvent.delivered.injEq] at e
    obtain ⟨-, rfl, rfl, -, -⟩ := e
    exact ⟨d, List.mem_append_right _ (List.mem_singleton_self _), rfl, rfl⟩
  · obtain ⟨d', hd', h1, h2⟩ := hint a n ⟨time, t, hm⟩
    exact ⟨d', List.mem_append_left _ hd', h1, h2⟩

end LeanChat.Security
