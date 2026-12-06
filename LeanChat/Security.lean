import LeanChat.Trust.Assumptions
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
* `authenticity` and `confidentiality`, under `Trust.Assumptions`: through `DolevYaoSound`, each
  run has a symbolic counterpart with the same `sent` and `delivered` events, and the symbolic
  theorems carry over. Confidentiality is stated of that counterpart: the symbolic text standing
  for the body is never learned. What that means about bytes is what `DolevYaoSound` asserts.
* `delivered_only_to`: a message an honest user sent is delivered by its recipient only, with its
  time and body (`authenticity` with `rngFresh`).
* `no_replay` and `deliveries_le_one` need **no assumption**: they follow from check 6 of the
  concrete code, given counters that count what was delivered. `accept_exec` shows the client
  provides them: `Client.accept` (what `lean-chat open`, `inbox` and `chat` run, also on held
  messages) is the `recv` step of `Exec`, as long as the client's state is intact
  (`localStateIntegrity`).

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
    (hs : ∀ j, Event.skipped B A j ∉ evs) : deliveredSeq evs B A <+: sentSeq evs A B :=
  Model.delivered_prefix h hA hs

/-- **Ordered delivery with skips** (symbolic): from an honest sender, every number below the one
    `B` expects is a message delivered exactly as sent, or inside a gap `B`'s user skipped. -/
theorem delivered_except_skips (h : Trace bad evs) {B A : Agent} (hA : A ∉ bad) {i : Nat}
    (hi : i < nextIn evs B A) :
    (∃ x ∈ deliveredSeq evs B A, x.2.1 = i ∧ x ∈ sentSeq evs A B) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ Event.skipped B A j :: evs₀ ∧ nextIn evs₀ B A ≤ i ∧ i < j :=
  Model.delivered_except_skips h hA hi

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

theorem obs_eq_sent {γ : Concretization} {sev : Model.Event} {a b : Fpr} {n : List UInt8}
    {q time : Nat} {t : List UInt8} (h : γ.obs sev = some (.sent a b n q time t)) :
    ∃ a' b' n' t', sev = .sent a' b' n' q time t' ∧ γ.agent a' = a ∧ γ.agent b' = b ∧
      γ.nonce n' = n ∧ γ.text t' = t := by
  cases sev <;> simp only [Concretization.obs, Option.some.injEq, reduceCtorEq, CEvent.sent.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem obs_eq_delivered {γ : Concretization} {sev : Model.Event} {b a : Fpr} {n : List UInt8}
    {q time now : Nat} {t : List UInt8} (h : γ.obs sev = some (.delivered b a n q time t now)) :
    ∃ b' a' n' t', sev = .delivered b' a' n' q time t' now ∧ γ.agent b' = b ∧ γ.agent a' = a ∧
      γ.nonce n' = n ∧ γ.text t' = t := by
  cases sev <;> simp only [Concretization.obs, Option.some.injEq, reduceCtorEq,
    CEvent.delivered.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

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
  | net _ ih | recv _ _ _ _ _ ih | outside _ _ _ _ _ ih | skip _ _ _ ih =>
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
  obtain ⟨γ, sevs, htr, hc⟩ :=
    asm.dolevYao w evs asm.keyBinding asm.localSecrecy asm.signatureDomain h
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

/-- **Confidentiality** (concrete): the run's symbolic counterpart keeps every message to an honest
    recipient secret. For each such message it has a `sent` event standing for it, whose text the
    attacker never learns and which no client but the recipient's delivers. -/
theorem confidentiality (asm : Assumptions w evs) (h : Exec w evs) :
    ∃ (γ : Concretization) (sevs : List Model.Event),
      Model.Trace (γ.bad w) sevs ∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs ∧
      ∀ A B n q time t, CEvent.sent A B n q time t ∈ evs → w.honest B →
        ∃ a b n' t', Model.Event.sent a b n' q time t' ∈ sevs ∧ γ.agent a = A ∧ γ.agent b = B ∧
          γ.nonce n' = n ∧ γ.text t' = t ∧
          Model.Msg.text t' ∉ Model.analz (Model.spies (γ.bad w) sevs) ∧
          ∀ C a'' m r time' now, Model.Event.delivered C a'' m r time' t' now ∈ sevs → C = b := by
  obtain ⟨γ, sevs, htr, hc⟩ :=
    asm.dolevYao w evs asm.keyBinding asm.localSecrecy asm.signatureDomain h
  refine ⟨γ, sevs, htr, hc, fun A B n q time t hs hB => ?_⟩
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
  | @recv evs B' skB next x e now' _ _ _ hnext hrecv ih =>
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
  | net _ ih | outside _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd
    simpa [nextOf, CEvent.nextStep] using ih hd

/-- **An honest client delivers message number `q` from a sender at most once**, whatever its id,
    time and body: check 6 of the concrete code, with counters read from what was delivered. -/
theorem deliveries_le_one (h : Exec w evs) (B A : Fpr) (q : Nat) :
    evs.countP (CEvent.isDeliveryOf B A q) ≤ 1 := by
  induction h with
  | nil => simp
  | @recv evs B' skB next x e now' hr _ _ hnext hrecv ih =>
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
  | send _ _ _ _ _ _ ih | net _ ih | outside _ _ _ _ _ ih | skip _ _ _ ih =>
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
  | @recv evs B' skB next x e now' _ _ _ _ hrecv ih =>
    have hclock := Core.receive_on_time (S := Concrete.scheme) hrecv
    simp only [List.mem_cons, CEvent.delivered.injEq] at hd
    rcases hd with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | hd
    · exact window_eq_timely.mp hclock
    · exact ih hd
  | send _ _ _ _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd; exact ih hd
  | net _ ih | outside _ _ _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hd; exact ih hd

/-- **Timely authenticity** (concrete): a message an honest user's client delivers as from honest
    `A` was sent by `A`, as it is, with a signed time at most `maxAge` before the receiver's clock
    when it delivered it. -/
theorem delivered_within (asm : Assumptions w evs) (h : Exec w evs) {A B : Fpr} {n : List UInt8}
    {q time now : Nat} {t : List UInt8} (hd : CEvent.delivered B A n q time t now ∈ evs)
    (hA : w.honest A) : CEvent.sent A B n q time t ∈ evs ∧ now ≤ time + maxAge :=
  ⟨authenticity asm h hd hA, (Exec.delivered_fresh h hd).1⟩

/-! ## The client is the `recv` and `skip` steps -/

/-- **`Client.accept` is the `recv` step of `Exec`**: a message the client delivers, from a state
    whose counters are the run's (`localStateIntegrity`: the inbox records what this user
    delivered and skipped), extends the run by a `recv`, and the new state's counters are again the
    run's. -/
theorem accept_exec (h : Exec w evs) {B : Fpr} {skB : OpenPGP.SecretKeyBlock}
    {contacts : List Client.Contact} {now : Nat} {st : Client.State} {x : List UInt8}
    {d : Client.Delivered}
    (hB : w.honest B) (hsk : w.secretKey B = some skB) (hc : Client.pinned contacts = w.contacts B)
    (hint : Environment.localStateIntegrity evs B st)
    (hacc : (Client.accept skB contacts now st x).2 = .delivered d) :
    Exec w (.delivered B d.env.fromFpr d.env.msgId d.env.seq d.env.timestamp d.env.body now :: evs) ∧
      Environment.localStateIntegrity
        (.delivered B d.env.fromFpr d.env.msgId d.env.seq d.env.timestamp d.env.body now :: evs) B
        (Client.accept skB contacts now st x).1 := by
  obtain ⟨hrecv, hin, -⟩ := Client.accept_delivered hacc
  rw [hc] at hrecv
  have hseq : d.env.seq = st.next d.env.fromFpr := Core.receive_in_order (S := Concrete.scheme) hrecv
  refine ⟨Exec.recv h hB hsk hint hrecv, fun a => ?_⟩
  simp only [Client.State.next, hin, Client.accept_archived, Client.nextAfter_append, Client.Entry.fromFpr, Client.Entry.next,
    nextOf_cons, CEvent.nextStep, true_and]
  have ha := hint a
  simp only [Client.State.next] at ha hseq
  split <;> simp_all

/-- **`Client.State.skipGap` is the `skip` step of `Exec`**: a gap the client's user accepts, from a
    state whose counters are the run's, extends the run by a `skip` to the lowest held number, and
    the new state's counters are again the run's. -/
theorem skip_exec (h : Exec w evs) {B : Fpr} {contacts : List Client.Contact} {st st' : Client.State}
    {f : Fpr} {a j : Nat} (hB : w.honest B) (hint : Environment.localStateIntegrity evs B st)
    (hs : st.skipGap contacts f = some (st', a, j)) :
    Exec w (.skipped B f j :: evs) ∧ Environment.localStateIntegrity (.skipped B f j :: evs) B st' := by
  obtain ⟨rfl, hlt, hin, -, -, -, har⟩ := Client.skipGap_eq_some hs
  refine ⟨Exec.skip h hB (by rw [← hint f]; exact hlt), fun a' => ?_⟩
  simp only [Client.State.next, hin, har, Client.nextAfter_append, Client.Entry.fromFpr, Client.Entry.next,
    nextOf_cons, CEvent.nextStep, true_and]
  have ha := hint a'
  simp only [Client.State.next] at ha
  split <;> simp_all

/-- **Archiving is invisible to the run** (D12): the archived state's counters are the same, so
    `localStateIntegrity` still holds and no event is needed. -/
theorem archive_integrity {B : Fpr} {st : Client.State} (hint : Environment.localStateIntegrity evs B st)
    (n : Nat) : Environment.localStateIntegrity evs B (st.archive n).1 := fun a => by
  rw [Client.archive_next]; exact hint a

end LeanChat.Security
