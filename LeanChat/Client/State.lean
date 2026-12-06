import LeanChat.Protocol.Concrete

/-!
# The client's state, and accepting a message (`docs/PLAN.md` §2.3, §10.1)

A profile's state is its inbox (every delivered message, in order), the messages it holds because
they arrived early, and the sequence numbers it uses for its own messages (D8).

**The number expected from each sender is read from the inbox** (`State.next`): it is the number of
messages delivered from that sender. The inbox is the one file a delivery writes, so the counters can
never disagree with it, even after a crash.

`accept` is the one way a message gets delivered: it runs `Protocol.Concrete.receive` against the
contacts and `State.next`, and on success appends the message to the inbox. A message that is `early`
(its number is ahead of the one expected) and passes checks 1–5 is **held** (D10), up to
`maxHeldPerSender` per sender. After a delivery, `release` retries the held messages whose turn has
come, each with `accept`, so a held message is delivered only by the same checks as any other.
`receiveOne` is `accept` then `release`.

Proved:
* `inbox_in_order`: in a state with the invariant `State.Inv`, the messages from each sender carry
  the numbers 0, 1, …, k−1, in that order, where k is `State.next` for that sender;
* `accept_inv`, `release_inv`, `receiveOne_inv`: every step keeps the invariant;
* `Inv.nodup`: no `(sender, seq)` is delivered twice: no replay;
* `acceptAll_inv`, `acceptAll_nodup`: from the empty state, for any sequence of messages.

The store checks the invariant when it loads the inbox.
-/

namespace LeanChat.Client

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-- A contact: a name, and a key pinned under the fingerprint the user checked out of band. -/
structure Contact where
  name : String
  fingerprint : List UInt8
  key : KeyBlock

/-- The contacts as `Concrete.receive` takes them. -/
def pinned (cs : List Contact) : Contacts := cs.map fun c => (c.fingerprint, c.key)

def senderName (cs : List Contact) (fpr : List UInt8) : String :=
  ((cs.find? (·.fingerprint == fpr)).map (·.name)).getD "?"

/-- A delivered message: the sender's contact name and the envelope. -/
structure Delivered where
  sender : String
  env : ByteEnvelope
  deriving Repr, DecidableEq, Inhabited

/-- What identifies a message for replay protection: its sender and sequence number. -/
def Delivered.key (d : Delivered) : List UInt8 × Nat := (d.env.fromFpr, d.env.seq)

/-- A message that arrived early, kept to be retried: its sender, its number, its bytes. -/
structure Held where
  fromFpr : List UInt8
  seq : Nat
  wire : List UInt8
  deriving Repr, DecidableEq, Inhabited

structure State where
  inbox : List Delivered := []
  held : List Held := []
  /-- For each recipient, the number our next message to it carries. -/
  sent : Counters := {}
  deriving Repr, DecidableEq, Inhabited

/-- The number of messages in `l` from `f`. -/
def countFrom (l : List Delivered) (f : List UInt8) : Nat := l.countP (·.env.fromFpr == f)

/-- The number expected next from `f`: how many messages from `f` were delivered. -/
def State.next (st : State) (f : List UInt8) : Nat := countFrom st.inbox f

inductive Decision where
  | delivered (d : Delivered)
  /-- Early, so held: from `sender`, message `got` arrived but message `expected` has not. -/
  | held (sender : String) (expected got : Nat)
  | rejected (r : Rejection)
  deriving Repr, DecidableEq

/-- At most this many messages are held per sender; beyond, early messages are refused. -/
def maxHeldPerSender : Nat := 1000

/-- Hold `w`, the message `e`, unless that sender's number is held already. -/
def State.hold (st : State) (e : ByteEnvelope) (w : List UInt8) : State :=
  if st.held.any (fun h => h.fromFpr == e.fromFpr && h.seq == e.seq) then st
  else { st with held := st.held ++ [⟨e.fromFpr, e.seq, w⟩] }

/-- Receive a message (checks 1–6). Accepted: append it to the inbox. Early (and authentic): hold it. -/
def accept (me : SecretKeyBlock) (contacts : List Contact) (st : State) (w : List UInt8) : State × Decision :=
  match receive me (pinned contacts) st.next w with
  | .ok e =>
    let d : Delivered := ⟨senderName contacts e.fromFpr, e⟩
    ({ st with inbox := st.inbox ++ [d] }, .delivered d)
  | .error (.early n m) =>
    match authenticate me (pinned contacts) w with
    | .ok e =>
      if (st.held.filter (·.fromFpr == e.fromFpr)).length ≥ maxHeldPerSender then (st, .rejected (.early n m))
      else (st.hold e w, .held (senderName contacts e.fromFpr) n m)
    | .error r => (st, .rejected r)
  | .error r => (st, .rejected r)

/-- A held message whose turn has come. -/
def State.ready (st : State) : Option Held := st.held.find? (fun h => h.seq == st.next h.fromFpr)

/-- Forget held messages whose number has been delivered already. -/
def State.dropStale (st : State) : State :=
  { st with held := st.held.filter (fun h => decide (st.next h.fromFpr < h.seq)) }

/-- Retry held messages whose turn has come, each with `accept`, at most `fuel` times. -/
def release (me : SecretKeyBlock) (contacts : List Contact) : Nat → State → State × List Delivered
  | 0, st => (st.dropStale, [])
  | fuel + 1, st =>
    match st.ready with
    | none => (st.dropStale, [])
    | some h =>
      match accept me contacts { st with held := st.held.erase h } h.wire with
      | (st', .delivered d) =>
        let r := release me contacts fuel st'
        (r.1, d :: r.2)
      | (st', _) => release me contacts fuel st'

/-- Receive a message, and after a delivery release the held messages that have become next. The new
    state, what happened to the message, and the held messages delivered after it. -/
def receiveOne (me : SecretKeyBlock) (contacts : List Contact) (st : State) (w : List UInt8) :
    State × Decision × List Delivered :=
  match accept me contacts st w with
  | (st', .delivered d) =>
    let r := release me contacts st'.held.length st'
    (r.1, .delivered d, r.2)
  | (st', dec) => (st', dec, [])

/-- Receive messages one after the other. -/
def acceptAll (me : SecretKeyBlock) (contacts : List Contact) (st : State) (ws : List (List UInt8)) : State :=
  ws.foldl (fun st w => (receiveOne me contacts st w).1) st

/-- The number our next message to `to` carries. -/
def State.nextSent (st : State) (to : List UInt8) : Nat := st.sent.get to

/-- Count a message sent to `to`. -/
def State.recordSent (st : State) (to : List UInt8) : State :=
  { st with sent := st.sent.set to (st.sent.get to + 1) }

/-- Senders with held messages: the number expected from each, and how many are held. -/
def State.heldSummary (st : State) : List (List UInt8 × Nat × Nat) :=
  let senders := (st.held.map (·.fromFpr)).eraseDups
  senders.map fun f => (f, st.next f, (st.held.filter (·.fromFpr == f)).length)

/-! ## The invariant -/

/-- Each message carries the number of earlier messages, in `acc` and before it, from its sender. -/
def orderedFrom : List Delivered → List Delivered → Bool
  | _, [] => true
  | acc, d :: rest => d.env.seq == countFrom acc d.env.fromFpr && orderedFrom (acc ++ [d]) rest

/-- The invariant: each message in the inbox carries the number of earlier messages from its
    sender. -/
def State.Inv (st : State) : Prop := orderedFrom [] st.inbox = true

instance (st : State) : Decidable st.Inv := by unfold State.Inv; infer_instance

/-! ## Proofs -/

/-- Induction on a list from its end. -/
theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (append_singleton : ∀ l x, motive l → motive (l ++ [x])) (l : List α) : motive l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons x r ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

theorem countFrom_append (l l' : List Delivered) (f : List UInt8) :
    countFrom (l ++ l') f = countFrom l f + countFrom l' f := by
  simp [countFrom, List.countP_append]

theorem countFrom_singleton (d : Delivered) (f : List UInt8) :
    countFrom [d] f = if d.env.fromFpr = f then 1 else 0 := by
  by_cases h : d.env.fromFpr = f <;> simp [countFrom, h]

theorem orderedFrom_append (acc l : List Delivered) (d : Delivered) :
    orderedFrom acc (l ++ [d]) =
      (orderedFrom acc l && d.env.seq == countFrom (acc ++ l) d.env.fromFpr) := by
  induction l generalizing acc with
  | nil => simp [orderedFrom]
  | cons x xs ih =>
    simp only [List.cons_append, orderedFrom, ih, List.append_assoc, List.nil_append,
      Bool.and_assoc]

theorem ordered_snoc {l : List Delivered} {d : Delivered} :
    orderedFrom [] (l ++ [d]) = true ↔ orderedFrom [] l = true ∧ d.env.seq = countFrom l d.env.fromFpr := by
  rw [orderedFrom_append]; simp

/-- **In order, without gaps**: the messages from `f` carry 0, 1, …, k−1, with k their number. -/
theorem ordered_seqs {l : List Delivered} (h : orderedFrom [] l = true) (f : List UInt8) :
    ((l.filter (·.env.fromFpr == f)).map (·.env.seq)) = List.range (countFrom l f) := by
  induction l using snoc_induction with
  | nil => rfl
  | append_singleton l d ih =>
    obtain ⟨hl, hd⟩ := ordered_snoc.mp h
    rw [List.filter_append, List.map_append, ih hl, countFrom_append, countFrom_singleton]
    by_cases hf : d.env.fromFpr = f
    · subst hf
      simp [hd, List.range_succ]
    · simp [hf]

theorem ordered_seq_lt {l : List Delivered} (h : orderedFrom [] l = true) {d : Delivered} (hd : d ∈ l) :
    d.env.seq < countFrom l d.env.fromFpr := by
  have hs := ordered_seqs h d.env.fromFpr
  have hm : d.env.seq ∈ (l.filter (·.env.fromFpr == d.env.fromFpr)).map (·.env.seq) :=
    List.mem_map.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp⟩, rfl⟩
  rw [hs] at hm
  exact List.mem_range.mp hm

theorem ordered_nodup {l : List Delivered} (h : orderedFrom [] l = true) : (l.map Delivered.key).Nodup := by
  induction l using snoc_induction with
  | nil => exact List.nodup_nil
  | append_singleton l d ih =>
    obtain ⟨hl, hd⟩ := ordered_snoc.mp h
    rw [List.map_append]
    refine List.nodup_append.mpr ⟨ih hl, List.pairwise_singleton _ _, ?_⟩
    intro k hk k' hk'
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk'
    subst hk'
    intro heq
    subst heq
    obtain ⟨d', hd', hkey⟩ := List.mem_map.mp hk
    simp only [Delivered.key, Prod.mk.injEq] at hkey
    have := ordered_seq_lt hl hd'
    rw [hkey.1, hkey.2, ← hd] at this
    exact Nat.lt_irrefl _ this

/-- **The order of the inbox**: in a state with the invariant, the messages from each sender carry
    the numbers 0, 1, …, k−1, in that order, where k is the number expected next from it. -/
theorem inbox_in_order {st : State} (hi : st.Inv) (f : List UInt8) :
    ((st.inbox.filter (·.env.fromFpr == f)).map (·.env.seq)) = List.range (st.next f) :=
  ordered_seqs hi f

/-- **No replay**: in a state with the invariant, no sender and number is in the inbox twice. -/
theorem State.Inv.nodup {st : State} (hi : st.Inv) : (st.inbox.map Delivered.key).Nodup :=
  ordered_nodup hi

/-- What a delivery means: the message passed checks 1–6 against the state's counters, and is
    appended to the inbox. -/
theorem accept_delivered {me : SecretKeyBlock} {contacts : List Contact} {st : State} {w : List UInt8}
    {d : Delivered} (h : (accept me contacts st w).2 = .delivered d) :
    receive me (pinned contacts) st.next w = .ok d.env ∧
      (accept me contacts st w).1.inbox = st.inbox ++ [d] := by
  unfold accept at h ⊢
  split at h
  · rename_i e he
    cases h
    simp [he]
  · split at h
    · split at h <;> cases h
    · cases h
  · cases h

/-- What does not deliver leaves the inbox as it was. -/
theorem accept_inbox_of_not_delivered {me : SecretKeyBlock} {contacts : List Contact} {st : State}
    {w : List UInt8} (h : ∀ d, (accept me contacts st w).2 ≠ .delivered d) :
    (accept me contacts st w).1.inbox = st.inbox := by
  unfold accept at h ⊢
  split
  · rename_i e he
    exact absurd (by simp [he]) (h ⟨senderName contacts e.fromFpr, e⟩)
  · split
    · split
      · rfl
      · simp only [State.hold]; split <;> rfl
    · rfl
  · rfl

theorem accept_inv {me : SecretKeyBlock} {contacts : List Contact} {st : State} {w : List UInt8}
    (hi : st.Inv) : (accept me contacts st w).1.Inv := by
  by_cases hd : ∃ d, (accept me contacts st w).2 = .delivered d
  · obtain ⟨d, hd⟩ := hd
    obtain ⟨hr, hin⟩ := accept_delivered hd
    unfold State.Inv
    rw [hin]
    exact ordered_snoc.mpr ⟨hi, Core.receive_in_order (S := scheme) hr⟩
  · unfold State.Inv
    rw [accept_inbox_of_not_delivered (fun d h => hd ⟨d, h⟩)]
    exact hi

theorem release_inv {me : SecretKeyBlock} {contacts : List Contact} :
    ∀ (fuel : Nat) {st : State}, st.Inv → (release me contacts fuel st).1.Inv
  | 0, _, hi => hi
  | fuel + 1, st, hi => by
    unfold release
    split
    · exact hi
    · rename_i h _
      have hi' := accept_inv (me := me) (contacts := contacts) (w := h.wire)
        (st := { st with held := st.held.erase h }) hi
      generalize accept me contacts { st with held := st.held.erase h } h.wire = r at hi' ⊢
      obtain ⟨st', dec⟩ := r
      cases dec <;> exact release_inv fuel hi'

theorem receiveOne_inv {me : SecretKeyBlock} {contacts : List Contact} {st : State} {w : List UInt8}
    (hi : st.Inv) : (receiveOne me contacts st w).1.Inv := by
  have hi' := accept_inv (me := me) (contacts := contacts) (w := w) hi
  unfold receiveOne
  generalize accept me contacts st w = r at hi' ⊢
  obtain ⟨st', dec⟩ := r
  cases dec
  · exact release_inv _ hi'
  · exact hi'
  · exact hi'

theorem acceptAll_inv' (me : SecretKeyBlock) (contacts : List Contact) (ws : List (List UInt8)) :
    ∀ st : State, st.Inv → (acceptAll me contacts st ws).Inv := by
  induction ws with
  | nil => intro st hi; exact hi
  | cons w rest ih => intro st hi; exact ih _ (receiveOne_inv hi)

/-- From the empty state, the inbox is always in order: from each sender, 0, 1, …, k−1. -/
theorem acceptAll_inv (me : SecretKeyBlock) (contacts : List Contact) (ws : List (List UInt8)) :
    (acceptAll me contacts {} ws).Inv :=
  acceptAll_inv' me contacts ws {} rfl

/-- **No replay.** From the empty state, no sender and number is ever delivered twice. -/
theorem acceptAll_nodup (me : SecretKeyBlock) (contacts : List Contact) (ws : List (List UInt8)) :
    ((acceptAll me contacts {} ws).inbox.map Delivered.key).Nodup :=
  (acceptAll_inv me contacts ws).nodup

end LeanChat.Client
