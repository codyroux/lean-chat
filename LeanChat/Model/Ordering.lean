import LeanChat.Model.Authenticity

/-!
# Ordered delivery (`docs/PLAN.md` §10.1, Stage 33)

For the runs of lean-chat (`Trace`), what a recipient delivers from a sender, in the order it
delivered it (`deliveredSeq`), against what the sender sent it, in the order it sent it (`sentSeq`).
Each entry is a message's id, number, signed time and text.

* `sent_numbered`: an honest sender numbers its messages to each recipient 0, 1, 2, … in the order
  it sends them (the `send` rule, D8). Only honest agents send (`sent_honest`).
* `delivered_increasing`: the numbers a recipient delivers from a sender strictly increase, whoever
  the sender is (check 6).
* `delivered_mem_sent`: from an honest sender, each delivered message is one it sent, as it is
  (`authenticity`).
* **`delivered_prefix`**: from an honest sender, and with no skip, what `B` delivered from `A` is a
  prefix of what `A` sent to `B`: in order, nothing missing, nothing added. Only the most recent
  messages can be outstanding.
* **`delivered_except_skips`**: in general, every number below the one `B` expects from `A` is a
  message `B` delivered (from an honest `A`: exactly as sent), or lies in a gap `B`'s user skipped.

What goes wrong without check 6 is in `Model.Attacks` (`reorder_attack`, `drop_attack`).
-/

namespace LeanChat.Model

open Set Protocol Sym

variable {rcv : Receiver} {bad : Set Agent} {evs : List Event}

/-! ## The sequences -/

theorem sentBy_eq_some {A B : Agent} {ev : Event} {x : Nat × Nat × Nat × Nat} :
    sentBy A B ev = some x ↔ ∃ n q time t, ev = .sent A B n q time t ∧ x = (n, q, time, t) := by
  cases ev with
  | sent a b n q time t =>
    simp only [sentBy, Event.sent.injEq]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨n, q, time, t, by simp, rfl⟩
      · rintro ⟨n', q', time', t', ⟨-, -, rfl, rfl, rfl, rfl⟩, rfl⟩; rfl
    · rename_i h
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      rintro _ _ _ _ ⟨rfl, rfl, -⟩; exact absurd ⟨rfl, rfl⟩ h
  | _ => simp [sentBy]

theorem deliveredFrom_eq_some {B A : Agent} {ev : Event} {x : Nat × Nat × Nat × Nat} :
    deliveredFrom B A ev = some x ↔
      ∃ n q time t now, ev = .delivered B A n q time t now ∧ x = (n, q, time, t) := by
  cases ev with
  | delivered b a n q time t now =>
    simp only [deliveredFrom, Event.delivered.injEq]
    split
    · rename_i h; obtain ⟨rfl, rfl⟩ := h
      simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨n, q, time, t, now, by simp, rfl⟩
      · rintro ⟨n', q', time', t', now', ⟨-, -, rfl, rfl, rfl, rfl, -⟩, rfl⟩; rfl
    · rename_i h
      simp only [reduceCtorEq, false_iff, not_exists, not_and]
      rintro _ _ _ _ _ ⟨rfl, rfl, -⟩; exact absurd ⟨rfl, rfl⟩ h
  | _ => simp [deliveredFrom]

theorem mem_sentSeq {A B : Agent} {x : Nat × Nat × Nat × Nat} :
    x ∈ sentSeq evs A B ↔ ∃ n q time t, x = (n, q, time, t) ∧ Event.sent A B n q time t ∈ evs := by
  simp only [sentSeq, List.mem_filterMap, List.mem_reverse, sentBy_eq_some]
  constructor
  · rintro ⟨ev, hm, n, q, time, t, rfl, rfl⟩; exact ⟨n, q, time, t, rfl, hm⟩
  · rintro ⟨n, q, time, t, rfl, hm⟩; exact ⟨_, hm, n, q, time, t, rfl, rfl⟩

theorem mem_deliveredSeq {B A : Agent} {x : Nat × Nat × Nat × Nat} :
    x ∈ deliveredSeq evs B A ↔
      ∃ n q time t now, x = (n, q, time, t) ∧ Event.delivered B A n q time t now ∈ evs := by
  simp only [deliveredSeq, List.mem_filterMap, List.mem_reverse, deliveredFrom_eq_some]
  constructor
  · rintro ⟨ev, hm, n, q, time, t, now, rfl, rfl⟩; exact ⟨n, q, time, t, now, rfl, hm⟩
  · rintro ⟨n, q, time, t, now, rfl, hm⟩; exact ⟨_, hm, n, q, time, t, now, rfl, rfl⟩

theorem sentSeq_cons (ev : Event) (A B : Agent) :
    sentSeq (ev :: evs) A B = sentSeq evs A B ++ (sentBy A B ev).toList := by
  cases h : sentBy A B ev <;> simp [sentSeq, h]

theorem deliveredSeq_cons (ev : Event) (B A : Agent) :
    deliveredSeq (ev :: evs) B A = deliveredSeq evs B A ++ (deliveredFrom B A ev).toList := by
  cases h : deliveredFrom B A ev <;> simp [deliveredSeq, h]

theorem deliveredSeq_mono {B A : Agent} (ev : Event) {x : Nat × Nat × Nat × Nat}
    (h : x ∈ deliveredSeq evs B A) : x ∈ deliveredSeq (ev :: evs) B A := by
  rw [deliveredSeq_cons]; exact List.mem_append_left _ h

/-! ## Sending -/

/-- **An honest sender numbers its messages to each recipient 0, 1, 2, …**, in the order it sends
    them. -/
theorem sent_numbered (h : Run rcv bad evs) (A B : Agent) :
    (sentSeq evs A B).map (·.2.1) = List.range (sentSeq evs A B).length := by
  induction h with
  | nil => rfl
  | @send evs A' B' n q time k t X _ _ _ _ _ hq _ ih =>
    rw [sentSeq_cons, sentSeq_cons]
    simp only [sentBy]
    by_cases hab : A' = A ∧ B' = B
    · obtain ⟨rfl, rfl⟩ := hab
      simp [ih, List.range_succ, hq]
    · simp [hab, ih]
  | fake _ _ ih | gen _ _ _ ih | recv _ _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    rw [sentSeq_cons]; simpa [sentBy] using ih

/-! ## Delivering -/

/-- **The numbers delivered from a sender strictly increase**, whoever the sender is (check 6). -/
theorem delivered_increasing (h : Trace bad evs) (B A : Agent) :
    ((deliveredSeq evs B A).map (·.2.1)).Pairwise (· < ·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @recv evs B' contacts X e now' hr _ hX hrcv ih =>
    obtain ⟨-, -, -, -, hseq⟩ := receive_eq_ok.mp hrcv
    rw [deliveredSeq_cons]
    simp only [deliveredFrom]
    by_cases hb : B' = B ∧ e.fromFpr = A
    · obtain ⟨rfl, rfl⟩ := hb
      simp only [and_self, ↓reduceIte, Option.toList_some, List.map_append, List.map_cons, List.map_nil]
      refine List.pairwise_append.mpr ⟨ih, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      obtain ⟨n, q, time, t, now, rfl, hm⟩ := mem_deliveredSeq.mp hx
      rw [hseq]
      exact delivered_seq_lt hr hm
    · simpa [hb] using ih
  | send _ _ _ _ _ _ _ ih =>
    rw [deliveredSeq_cons, deliveredSeq_cons]; simpa [deliveredFrom] using ih
  | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    rw [deliveredSeq_cons]; simpa [deliveredFrom] using ih

/-- From an honest sender, each delivered message is one it sent to that recipient, as it is. -/
theorem delivered_mem_sent (h : Trace bad evs) {B A : Agent} (hA : A ∉ bad)
    {x : Nat × Nat × Nat × Nat} (hx : x ∈ deliveredSeq evs B A) : x ∈ sentSeq evs A B := by
  obtain ⟨n, q, time, t, now, rfl, hm⟩ := mem_deliveredSeq.mp hx
  exact mem_sentSeq.mpr ⟨n, q, time, t, rfl, authenticity h hm hA⟩

/-- Without skips, the number expected from a sender is how many messages were delivered from it. -/
theorem nextIn_eq_length {B A : Agent} :
    ∀ {evs : List Event}, (∀ j, Event.skipped B A j ∉ evs) →
      nextIn evs B A = (deliveredSeq evs B A).length
  | [], _ => rfl
  | ev :: evs, hs => by
    have ih := nextIn_eq_length (evs := evs) (fun j hj => hs j (List.mem_cons_of_mem _ hj))
    rw [nextIn_cons, deliveredSeq_cons, List.length_append, ← ih]
    cases ev with
    | delivered b a n q time t now =>
      simp only [nextStep, deliveredFrom]
      split <;> simp
    | skipped b a j =>
      simp only [nextStep, deliveredFrom, Option.toList_none, List.length_nil, Nat.add_zero]
      split
      · rename_i hb; obtain ⟨rfl, rfl⟩ := hb; exact absurd (List.mem_cons_self ..) (hs j)
      · rfl
    | _ => simp [nextStep, deliveredFrom]

/-- Without skips, the numbers delivered from a sender are 0, 1, 2, …, in order. -/
theorem delivered_numbered (h : Trace bad evs) {B A : Agent} (hs : ∀ j, Event.skipped B A j ∉ evs) :
    (deliveredSeq evs B A).map (·.2.1) = List.range (deliveredSeq evs B A).length := by
  induction h with
  | nil => rfl
  | @recv evs B' contacts X e now' hr _ hX hrcv ih =>
    have hs' : ∀ j, Event.skipped B A j ∉ evs := fun j hj => hs j (List.mem_cons_of_mem _ hj)
    obtain ⟨-, -, -, -, hseq⟩ := receive_eq_ok.mp hrcv
    rw [deliveredSeq_cons]
    simp only [deliveredFrom]
    by_cases hb : B' = B ∧ e.fromFpr = A
    · obtain ⟨rfl, rfl⟩ := hb
      simp [ih hs', List.range_succ, hseq, nextIn_eq_length hs']
    · simpa [hb] using ih hs'
  | send _ _ _ _ _ _ _ ih =>
    rw [deliveredSeq_cons, deliveredSeq_cons]
    simpa [deliveredFrom] using ih (fun j hj => hs j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)))
  | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih =>
    rw [deliveredSeq_cons]
    simpa [deliveredFrom] using ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))
  | @skip evs B' A' j _ _ _ ih =>
    rw [deliveredSeq_cons]
    simpa [deliveredFrom] using ih (fun j hj => hs j (List.mem_cons_of_mem _ hj))

/-- Two lists numbered 0, 1, 2, …, the first's entries all in the second: the first is a prefix. -/
theorem prefix_of_numbered {α : Type} {num : α → Nat} {d s : List α}
    (hd : d.map num = List.range d.length) (hs : s.map num = List.range s.length)
    (hsub : ∀ x ∈ d, x ∈ s) : d <+: s := by
  have qd : ∀ i (hi : i < d.length), num d[i] = i := fun i hi => by
    have := congrArg (·[i]?) hd
    simp only [List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem hi] at this
    simpa using this
  have qs : ∀ i (hi : i < s.length), num s[i] = i := fun i hi => by
    have := congrArg (·[i]?) hs
    simp only [List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem hi] at this
    simpa using this
  -- Each entry of `d` is the entry of `s` with its number, at the same place.
  have same : ∀ i (hi : i < d.length), ∃ hi' : i < s.length, s[i] = d[i] := fun i hi => by
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp (hsub _ (List.getElem_mem hi))
    have : j = i := by rw [← qs j hj, ← qd i hi, he]
    subst this
    exact ⟨hj, he⟩
  have hlen : d.length ≤ s.length := by
    rcases Nat.eq_zero_or_pos d.length with h0 | hpos
    · omega
    · obtain ⟨h', -⟩ := same (d.length - 1) (by omega); omega
  refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_)
  obtain ⟨hi', he⟩ := same i h1
  simp [he]

/-- **Ordered delivery** (§10.1): from an honest sender, with no gap skipped, what `B` delivered from
    `A` is a prefix of what `A` sent to `B`: the same messages, in the same order, none missing in
    between, none added. Only the last messages `A` sent can still be outstanding. -/
theorem delivered_prefix (h : Trace bad evs) {A B : Agent} (hA : A ∉ bad)
    (hs : ∀ j, Event.skipped B A j ∉ evs) : deliveredSeq evs B A <+: sentSeq evs A B :=
  prefix_of_numbered (delivered_numbered h hs) (sent_numbered h A B)
    (fun _ hx => delivered_mem_sent h hA hx)

/-- **Every number below the one expected is accounted for**: a message `B` delivered from `A`
    with that number, or a gap `B`'s user skipped (a `skipped` event moving `B`'s number for `A` from
    at most it to beyond it). -/
theorem delivered_or_skipped (h : Trace bad evs) {B A : Agent} {i : Nat} (hi : i < nextIn evs B A) :
    (∃ x ∈ deliveredSeq evs B A, x.2.1 = i) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ Event.skipped B A j :: evs₀ ∧ nextIn evs₀ B A ≤ i ∧ i < j := by
  -- What holds of a run holds of a longer one.
  have lift : ∀ (ev : Event) (evs : List Event),
      ((∃ x ∈ deliveredSeq evs B A, x.2.1 = i) ∨
        ∃ j evs₁ evs₀, evs = evs₁ ++ Event.skipped B A j :: evs₀ ∧ nextIn evs₀ B A ≤ i ∧ i < j) →
      ((∃ x ∈ deliveredSeq (ev :: evs) B A, x.2.1 = i) ∨
        ∃ j evs₁ evs₀, ev :: evs = evs₁ ++ Event.skipped B A j :: evs₀ ∧ nextIn evs₀ B A ≤ i ∧ i < j) := by
    rintro ev evs (⟨x, hx, hq⟩ | ⟨j, evs₁, evs₀, rfl, h1, h2⟩)
    · exact .inl ⟨x, deliveredSeq_mono ev hx, hq⟩
    · exact .inr ⟨j, ev :: evs₁, evs₀, rfl, h1, h2⟩
  induction h with
  | nil => simp at hi
  | @recv evs B' contacts X e now' hr _ hX hrcv ih =>
    obtain ⟨-, -, -, -, hseq⟩ := receive_eq_ok.mp hrcv
    simp only [nextIn_cons, nextStep] at hi
    by_cases hb : B' = B ∧ e.fromFpr = A
    · obtain ⟨rfl, rfl⟩ := hb
      simp only [and_self, ↓reduceIte] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact lift _ _ (ih hi)
      · refine .inl ⟨(e.msgId, e.seq, e.timestamp, e.body), ?_, hseq⟩
        rw [deliveredSeq_cons]; simp [deliveredFrom]
    · simp only [hb, ↓reduceIte] at hi
      exact lift _ _ (ih hi)
  | @skip evs B' A' j hr _ hj ih =>
    simp only [nextIn_cons, nextStep] at hi
    by_cases hb : B' = B ∧ A' = A
    · obtain ⟨rfl, rfl⟩ := hb
      simp only [and_self, ↓reduceIte] at hi
      by_cases hlt : i < nextIn evs B' A'
      · exact lift _ _ (ih hlt)
      · exact .inr ⟨j, [], evs, rfl, by omega, hi⟩
    · simp only [hb, ↓reduceIte] at hi
      exact lift _ _ (ih hi)
  | @send evs A' B' n q time k t X _ _ _ _ _ _ _ ih =>
    simp only [nextIn_cons, nextStep] at hi
    exact lift _ _ (lift _ _ (ih hi))
  | fake _ _ ih | gen _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih =>
    simp only [nextIn_cons, nextStep] at hi
    exact lift _ _ (ih hi)

/-- **Ordered delivery with skips**: from an honest sender, every number below the one `B` expects
    is either a message `B` delivered, exactly as `A` sent it to `B`, or inside a gap `B`'s user
    skipped. -/
theorem delivered_except_skips (h : Trace bad evs) {B A : Agent} (hA : A ∉ bad) {i : Nat}
    (hi : i < nextIn evs B A) :
    (∃ x ∈ deliveredSeq evs B A, x.2.1 = i ∧ x ∈ sentSeq evs A B) ∨
      ∃ j evs₁ evs₀, evs = evs₁ ++ Event.skipped B A j :: evs₀ ∧ nextIn evs₀ B A ≤ i ∧ i < j := by
  rcases delivered_or_skipped h hi with ⟨x, hx, hq⟩ | hskip
  · exact .inl ⟨x, hx, hq, delivered_mem_sent h hA hx⟩
  · exact .inr hskip

end LeanChat.Model
