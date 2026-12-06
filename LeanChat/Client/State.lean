import LeanChat.Protocol.Concrete
import LeanChat.OpenPGP.Armor

/-!
# The client's state, and accepting a message (`docs/PLAN.md` §2.3, §10.1)

A profile's state is its inbox, the messages it holds because they arrived early, the sequence
numbers it uses for its own messages (D8), and its outbox (D11). The oldest inbox entries can be
archived (`State.archive`, D12): they leave the inbox, and `archived` keeps, per sender, the number
they reached.

**The inbox is a list of entries**: a delivered message, or a gap the user accepted (`Entry.skip`,
D10: "the messages from this sender numbered `first` to `upto − 1` never arrived"). **The number
expected from each sender is read from the inbox** (`State.next`): one past the last entry from that
sender, or `archived` if the inbox has none. The inbox is the one file a delivery or a skip writes, so the counters can never disagree with
it, even after a crash.

`accept` is the one way a message gets delivered: it runs `Protocol.Concrete.receive` against the
contacts and `State.next`, and on success appends the message to the inbox. A message that is `early`
(its number is ahead of the one expected) and passes checks 1–5 is **held**, up to
`maxHeldPerSender` per sender. After a delivery, `release` retries the held messages whose turn has
come, each with `accept`, so a held message is delivered only by the same checks as any other.
`receiveOne` is `accept` then `release`. `skip` accepts the gap before the lowest held message from
a sender (`State.skipGap`), then releases.

Proved:
* `inbox_in_order`: in a state with the invariant `State.Inv`, the entries from each sender cover
  the numbers from `archived` up to `State.next` for that sender, each once, in that order: every
  number is a delivered message or inside a gap the user accepted;
* `archive_next`, `archive_inv`: archiving changes no counter and keeps the invariant;
* `accept_inv`, `release_inv`, `receiveOne_inv`, `skipGap_inv`, `skip_inv`: every step keeps the
  invariant;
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

/-- A delivered message: the sender's contact name, the envelope, and the receiver's clock when it
    was accepted (check 7). -/
structure Delivered where
  sender : String
  env : ByteEnvelope
  receivedAt : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- What identifies a message for replay protection: its sender and sequence number. -/
def Delivered.key (d : Delivered) : List UInt8 × Nat := (d.env.fromFpr, d.env.seq)

/-- An entry of the inbox. -/
inductive Entry where
  | message (d : Delivered)
  /-- The user accepted that `sender`'s messages numbered `first` to `upto − 1` never arrived. -/
  | skip (sender : String) (fromFpr : List UInt8) (first upto : Nat)
  deriving Repr, DecidableEq, Inhabited

def Entry.fromFpr : Entry → List UInt8
  | .message d => d.env.fromFpr
  | .skip _ f _ _ => f

/-- The first number an entry covers. -/
def Entry.first : Entry → Nat
  | .message d => d.env.seq
  | .skip _ _ a _ => a

/-- The number expected after an entry. -/
def Entry.next : Entry → Nat
  | .message d => d.env.seq + 1
  | .skip _ _ _ j => j

/-- The numbers an entry covers: a message its own, a skip the gap. -/
def Entry.covers (e : Entry) : List Nat := List.range' e.first (e.next - e.first)

def Entry.message? : Entry → Option Delivered
  | .message d => some d
  | .skip .. => none

/-- A message that arrived early, kept to be retried: its sender, its number, its bytes. -/
structure Held where
  fromFpr : List UInt8
  seq : Nat
  wire : List UInt8
  deriving Repr, DecidableEq, Inhabited

/-- A message composed and not yet acknowledged by the server: the recipient, its contact name, its
    number, the message armored. -/
structure Outgoing where
  to : List UInt8
  name : String
  seq : Nat
  message : String
  deriving Repr, DecidableEq, Inhabited

structure State where
  inbox : List Entry := []
  held : List Held := []
  /-- For each recipient, the number our next message to it carries. -/
  sent : Counters := {}
  /-- Messages composed but not yet accepted by the server, oldest first. -/
  outbox : List Outgoing := []
  /-- For each sender, the number its archived entries reached (D12). -/
  archived : Counters := {}
  deriving Repr, DecidableEq, Inhabited

/-- The number expected from `f` after the entries `l`, starting from `base`: one past the last
    entry from `f`. -/
def nextAfter (base : Counters) (l : List Entry) (f : List UInt8) : Nat :=
  l.foldl (fun n e => if e.fromFpr = f then e.next else n) (base.get f)

/-- The number expected next from `f`. -/
def State.next (st : State) (f : List UInt8) : Nat := nextAfter st.archived st.inbox f

/-- The delivered messages, in order. -/
def State.messages (st : State) : List Delivered := st.inbox.filterMap Entry.message?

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
def accept (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (st : State) (w : List UInt8) :
    State × Decision :=
  match receive me (pinned contacts) now st.next w with
  | .ok e =>
    let d : Delivered := { sender := senderName contacts e.fromFpr, env := e, receivedAt := now }
    ({ st with inbox := st.inbox ++ [.message d] }, .delivered d)
  | .error (.early n m) =>
    match authenticate me (pinned contacts) w with
    | .ok e =>
      if (st.held.filter (·.fromFpr == e.fromFpr)).length ≥ maxHeldPerSender then (st, .rejected (.early n m))
      else (st.hold e w, .held (senderName contacts e.fromFpr) n m)
    | .error r => (st, .rejected r)
  | .error r => (st, .rejected r)

/-- A held message whose turn has come. -/
def State.ready (st : State) : Option Held := st.held.find? (fun h => h.seq == st.next h.fromFpr)

/-- Forget held messages whose number has been delivered or skipped already. -/
def State.dropStale (st : State) : State :=
  { st with held := st.held.filter (fun h => decide (st.next h.fromFpr < h.seq)) }

/-- Retry held messages whose turn has come, each with `accept`, at most `fuel` times. -/
def release (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) : Nat → State → State × List Delivered
  | 0, st => (st.dropStale, [])
  | fuel + 1, st =>
    match st.ready with
    | none => (st.dropStale, [])
    | some h =>
      match accept me contacts now { st with held := st.held.erase h } h.wire with
      | (st', .delivered d) =>
        let r := release me contacts now fuel st'
        (r.1, d :: r.2)
      | (st', _) => release me contacts now fuel st'

/-- Receive a message, and after a delivery release the held messages that have become next. The new
    state, what happened to the message, and the held messages delivered after it. -/
def receiveOne (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (st : State) (w : List UInt8) :
    State × Decision × List Delivered :=
  match accept me contacts now st w with
  | (st', .delivered d) =>
    let r := release me contacts now st'.held.length st'
    (r.1, .delivered d, r.2)
  | (st', dec) => (st', dec, [])

/-- Receive messages one after the other. -/
def acceptAll (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (st : State)
    (ws : List (List UInt8)) : State :=
  ws.foldl (fun st w => (receiveOne me contacts now st w).1) st

/-- The lowest number held from `f`, if any. -/
def State.lowestHeld (st : State) (f : List UInt8) : Option Nat :=
  ((st.held.filter (·.fromFpr == f)).map (·.seq)).min?

/-- **Accept the gap before the lowest held message from `f`** (D10): the inbox records that the
    numbers from the one expected up to it never arrived. The new state, and the gap `[first, upto)`;
    nothing if no message from `f` is held beyond the number expected. -/
def State.skipGap (st : State) (contacts : List Contact) (f : List UInt8) : Option (State × Nat × Nat) :=
  match st.lowestHeld f with
  | some j =>
    if st.next f < j then
      some ({ st with inbox := st.inbox ++ [.skip (senderName contacts f) f (st.next f) j] }, st.next f, j)
    else none
  | none => none

/-- `skipGap`, then release the held messages that have become next: the new state, the gap, and the
    messages delivered after it. -/
def skip (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (st : State) (f : List UInt8) :
    Option (State × (Nat × Nat) × List Delivered) :=
  match st.skipGap contacts f with
  | some (st', a, j) =>
    let r := release me contacts now st'.held.length st'
    some (r.1, (a, j), r.2)
  | none => none

/-- The number our next message to `to` carries. -/
def State.nextSent (st : State) (to : List UInt8) : Nat := st.sent.get to

/-- Count a message sent to `to`. -/
def State.recordSent (st : State) (to : List UInt8) : State :=
  { st with sent := st.sent.set to (st.sent.get to + 1) }

/-- **The client's send step** (D8, D11): compose `body` to `c` with the next number for it, count
    that number as used and keep the message in the outbox. The new state, the outbox entry, and the
    message's bytes. -/
def State.prepareSend (st : State) (me : SecretKeyBlock) (c : Contact) (id : List UInt8) (time : Nat)
    (rnd : EncryptionRandomness) (body : List UInt8) : Except String (State × Outgoing × List UInt8) :=
  match compose me c.key id (st.nextSent c.fingerprint) time rnd body with
  | .error e => .error e
  | .ok w =>
    let o : Outgoing := { to := c.fingerprint, name := c.name, seq := st.nextSent c.fingerprint,
                          message := Armor.encode { kind := .message, data := Bytes.ofList w } }
    .ok ({ st.recordSent c.fingerprint with outbox := st.outbox ++ [o] }, o, w)

theorem prepareSend_eq_ok {st : State} {me : SecretKeyBlock} {c : Contact} {id : List UInt8}
    {time : Nat} {rnd : EncryptionRandomness} {body : List UInt8} {st' : State} {o : Outgoing}
    {w : List UInt8} (h : st.prepareSend me c id time rnd body = .ok (st', o, w)) :
    compose me c.key id (st.nextSent c.fingerprint) time rnd body = .ok w ∧
      o.seq = st.nextSent c.fingerprint ∧ st'.sent = (st.recordSent c.fingerprint).sent := by
  unfold State.prepareSend at h
  split at h
  · cases h
  · rename_i w' hw
    cases h
    exact ⟨hw, rfl, rfl⟩

/-- Senders with held messages: the number expected from each, and how many are held. -/
def State.heldSummary (st : State) : List (List UInt8 × Nat × Nat) :=
  let senders := (st.held.map (·.fromFpr)).eraseDups
  senders.map fun f => (f, st.next f, (st.held.filter (·.fromFpr == f)).length)

/-- The archived counters after `l`: each entry sets its sender's number. -/
def archiveAll (c : Counters) (l : List Entry) : Counters :=
  l.foldl (fun c e => c.set e.fromFpr e.next) c

/-- **Archive the first `n` inbox entries** (D12): they leave the inbox, and `archived` keeps the
    numbers they reached. The new state, and the entries archived. -/
def State.archive (st : State) (n : Nat) : State × List Entry :=
  ({ st with inbox := st.inbox.drop n, archived := archiveAll st.archived (st.inbox.take n) }, st.inbox.take n)

/-- How many of the oldest inbox entries are older than `cutoff` (messages signed before it, and the
    skips among them). -/
def State.olderThan (st : State) (cutoff : Nat) : Nat :=
  (st.inbox.takeWhile fun
    | .message d => decide (d.env.timestamp < cutoff)
    | .skip .. => true).length

/-! ## The invariant -/

/-- Each entry starts at the number expected from its sender after `acc` and the entries before it
    (from `base`), and covers at least one number. -/
def orderedFrom (base : Counters) : List Entry → List Entry → Bool
  | _, [] => true
  | acc, e :: rest =>
    e.first == nextAfter base acc e.fromFpr && decide (e.first < e.next) && orderedFrom base (acc ++ [e]) rest

/-- The invariant: each inbox entry starts at the number expected from its sender. -/
def State.Inv (st : State) : Prop := orderedFrom st.archived [] st.inbox = true

instance (st : State) : Decidable st.Inv := by unfold State.Inv; infer_instance

/-! ## Proofs -/

/-- Induction on a list from its end. -/
theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (append_singleton : ∀ l x, motive l → motive (l ++ [x])) (l : List α) : motive l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact nil
  | cons x r ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

variable {base : Counters}

theorem nextAfter_append (l : List Entry) (e : Entry) (f : List UInt8) :
    nextAfter base (l ++ [e]) f = if e.fromFpr = f then e.next else nextAfter base l f := by
  simp [nextAfter, List.foldl_append]

@[simp] theorem nextAfter_nil (f : List UInt8) : nextAfter base [] f = base.get f := rfl

theorem archiveAll_get (c : Counters) (l : List Entry) (f : List UInt8) :
    (archiveAll c l).get f = nextAfter c l f := by
  induction l generalizing c with
  | nil => rfl
  | cons e l ih =>
    simp only [archiveAll, List.foldl_cons] at ih ⊢
    rw [ih, nextAfter, nextAfter, List.foldl_cons, Counters.get_set]
    by_cases h : e.fromFpr = f
    · simp [h]
    · have : f ≠ e.fromFpr := fun e' => h e'.symm
      simp [h, this]

theorem nextAfter_append_list (c : Counters) (l m : List Entry) (f : List UInt8) :
    nextAfter c (l ++ m) f = nextAfter (archiveAll c l) m f := by
  simp only [nextAfter, List.foldl_append]
  rw [← nextAfter, ← archiveAll_get]

theorem orderedFrom_append (acc l : List Entry) (e : Entry) :
    orderedFrom base acc (l ++ [e]) =
      (orderedFrom base acc l &&
        (e.first == nextAfter base (acc ++ l) e.fromFpr && decide (e.first < e.next))) := by
  induction l generalizing acc with
  | nil => simp [orderedFrom]
  | cons x xs ih =>
    simp only [List.cons_append, orderedFrom, ih, List.append_assoc, List.nil_append, Bool.and_assoc]

theorem ordered_snoc {l : List Entry} {e : Entry} :
    orderedFrom base [] (l ++ [e]) = true ↔
      orderedFrom base [] l = true ∧ e.first = nextAfter base l e.fromFpr ∧ e.first < e.next := by
  rw [orderedFrom_append]; simp

/-- `orderedFrom` depends on its base and its earlier entries only through the numbers they give. -/
theorem orderedFrom_congr {c c' : Counters} :
    ∀ (l acc acc' : List Entry), (∀ m f, nextAfter c (acc ++ m) f = nextAfter c' (acc' ++ m) f) →
      orderedFrom c acc l = orderedFrom c' acc' l
  | [], _, _, _ => rfl
  | e :: r, acc, acc', h => by
    have h0 := h [] e.fromFpr
    simp only [List.append_nil] at h0
    simp only [orderedFrom, h0]
    rw [orderedFrom_congr r (acc ++ [e]) (acc' ++ [e]) (fun m f => by simpa using h (e :: m) f)]

theorem orderedFrom_append_list (c : Counters) (l m : List Entry) :
    orderedFrom c [] (l ++ m) = (orderedFrom c [] l && orderedFrom (archiveAll c l) [] m) := by
  induction m using snoc_induction with
  | nil => simp [orderedFrom]
  | append_singleton m e ih =>
    rw [← List.append_assoc, orderedFrom_append, ih, orderedFrom_append, List.nil_append, List.nil_append,
      nextAfter_append_list c l m, Bool.and_assoc]

/-- Each sender's number only grows along an ordered list. -/
theorem ordered_ge {l : List Entry} (h : orderedFrom base [] l = true) (f : List UInt8) :
    base.get f ≤ nextAfter base l f := by
  induction l using snoc_induction with
  | nil => simp
  | append_singleton l e ih =>
    obtain ⟨hl, hfirst, hlt⟩ := ordered_snoc.mp h
    rw [nextAfter_append]
    split
    · rename_i hf; subst hf; have := ih hl; omega
    · exact ih hl

theorem range'_append_range' {s a b : Nat} (h1 : s ≤ a) (h2 : a ≤ b) :
    List.range' s (a - s) ++ List.range' a (b - a) = List.range' s (b - s) := by
  have := List.range'_append (s := s) (m := a - s) (n := b - a) (step := 1)
  simp only [Nat.one_mul] at this
  rw [show s + (a - s) = a by omega] at this
  rw [this]
  congr 1
  omega

/-- **In order, without gaps**: the entries from `f` cover the numbers from `base` to the one expected
    next, each once, in order. -/
theorem ordered_covers {l : List Entry} (h : orderedFrom base [] l = true) (f : List UInt8) :
    (l.filter (·.fromFpr == f)).flatMap Entry.covers =
      List.range' (base.get f) (nextAfter base l f - base.get f) := by
  induction l using snoc_induction with
  | nil => simp
  | append_singleton l e ih =>
    obtain ⟨hl, hfirst, hlt⟩ := ordered_snoc.mp h
    rw [List.filter_append, List.flatMap_append, ih hl, nextAfter_append]
    by_cases hf : e.fromFpr = f
    · subst hf
      have hge := ordered_ge hl e.fromFpr
      have hc : e.covers = List.range' (nextAfter base l e.fromFpr) (e.next - nextAfter base l e.fromFpr) := by
        simp [Entry.covers, hfirst]
      simp only [beq_self_eq_true, List.filter_cons_of_pos, List.filter_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, hc, ↓reduceIte]
      exact range'_append_range' hge (by omega)
    · simp [hf]

theorem ordered_seq_lt {l : List Entry} (h : orderedFrom base [] l = true) {d : Delivered}
    (hd : Entry.message d ∈ l) : d.env.seq < nextAfter base l d.env.fromFpr := by
  have hs := ordered_covers h d.env.fromFpr
  have hm : d.env.seq ∈ (l.filter (·.fromFpr == d.env.fromFpr)).flatMap Entry.covers :=
    List.mem_flatMap.mpr ⟨.message d, List.mem_filter.mpr ⟨hd, by simp [Entry.fromFpr]⟩,
      by simp [Entry.covers, Entry.first, Entry.next]⟩
  rw [hs] at hm
  have := (List.mem_range'_1.mp hm).2
  have := ordered_ge h d.env.fromFpr
  omega

theorem ordered_nodup {l : List Entry} (h : orderedFrom base [] l = true) :
    ((l.filterMap Entry.message?).map Delivered.key).Nodup := by
  induction l using snoc_induction with
  | nil => exact List.nodup_nil
  | append_singleton l e ih =>
    obtain ⟨hl, hfirst, -⟩ := ordered_snoc.mp h
    cases e with
    | skip sender f a j =>
      have hfm : (l ++ [Entry.skip sender f a j]).filterMap Entry.message? = l.filterMap Entry.message? := by
        simp [List.filterMap_append, Entry.message?]
      rw [hfm]; exact ih hl
    | message d =>
      have hfm : (l ++ [Entry.message d]).filterMap Entry.message? = l.filterMap Entry.message? ++ [d] := by
        simp [List.filterMap_append, Entry.message?]
      rw [hfm, List.map_append]
      refine List.nodup_append.mpr ⟨ih hl, List.pairwise_singleton _ _, ?_⟩
      intro k hk k' hk'
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hk'
      subst hk'
      intro heq
      subst heq
      obtain ⟨d', hd', hkey⟩ := List.mem_map.mp hk
      obtain ⟨e', he', hm⟩ := List.mem_filterMap.mp hd'
      cases e' with
      | skip => simp [Entry.message?] at hm
      | message d'' =>
        simp only [Entry.message?, Option.some.injEq] at hm
        subst hm
        simp only [Delivered.key, Prod.mk.injEq] at hkey
        have := ordered_seq_lt hl he'
        simp only [Entry.first, Entry.fromFpr] at hfirst
        rw [hkey.1, hkey.2, ← hfirst] at this
        exact Nat.lt_irrefl _ this

/-- **The order of the inbox**: in a state with the invariant, the entries from each sender cover
    the numbers from where its archived entries stopped up to the one expected next, each once, in
    that order: every number is a message delivered, or inside a gap the user accepted. Without
    archived entries, that is 0, 1, …, k−1 (`inbox_in_order_of_unarchived`). -/
theorem inbox_in_order {st : State} (hi : st.Inv) (f : List UInt8) :
    (st.inbox.filter (·.fromFpr == f)).flatMap Entry.covers =
      List.range' (st.archived.get f) (st.next f - st.archived.get f) :=
  ordered_covers hi f

theorem inbox_in_order_of_unarchived {st : State} (hi : st.Inv) (ha : st.archived = {}) (f : List UInt8) :
    (st.inbox.filter (·.fromFpr == f)).flatMap Entry.covers = List.range (st.next f) := by
  rw [inbox_in_order hi, ha, List.range_eq_range']
  simp [Counters.get]

/-- **Archiving changes no counter.** -/
theorem archive_next (st : State) (n : Nat) (f : List UInt8) : (st.archive n).1.next f = st.next f := by
  simp only [State.archive, State.next]
  rw [← nextAfter_append_list, List.take_append_drop]

/-- **Archiving keeps the invariant.** -/
theorem archive_inv {st : State} (hi : st.Inv) (n : Nat) : (st.archive n).1.Inv := by
  unfold State.Inv at hi ⊢
  simp only [State.archive]
  rw [← List.take_append_drop n st.inbox, orderedFrom_append_list] at hi
  exact (Bool.and_eq_true _ _ ▸ hi).2

/-- **No replay**: in a state with the invariant, no sender and number is delivered twice. -/
theorem State.Inv.nodup {st : State} (hi : st.Inv) : (st.messages.map Delivered.key).Nodup :=
  ordered_nodup hi

/-- What a delivery means: the message passed checks 1–6 against the state's counters, and is
    appended to the inbox. -/
theorem accept_delivered {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State} {w : List UInt8}
    {d : Delivered} (h : (accept me contacts now st w).2 = .delivered d) :
    receive me (pinned contacts) now st.next w = .ok d.env ∧
      (accept me contacts now st w).1.inbox = st.inbox ++ [.message d] ∧ d.receivedAt = now := by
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
theorem accept_inbox_of_not_delivered {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State}
    {w : List UInt8} (h : ∀ d, (accept me contacts now st w).2 ≠ .delivered d) :
    (accept me contacts now st w).1.inbox = st.inbox := by
  unfold accept at h ⊢
  split
  · rename_i e he
    exact absurd (by simp [he]) (h { sender := senderName contacts e.fromFpr, env := e, receivedAt := now })
  · split
    · split
      · rfl
      · simp only [State.hold]; split <;> rfl
    · rfl
  · rfl

/-- Receiving leaves the archived counters alone. -/
theorem accept_archived (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (st : State) (w : List UInt8) :
    (accept me contacts now st w).1.archived = st.archived := by
  unfold accept
  split
  · rfl
  · split
    · split
      · rfl
      · simp only [State.hold]; split <;> rfl
    · rfl
  · rfl

theorem accept_inv {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State} {w : List UInt8}
    (hi : st.Inv) : (accept me contacts now st w).1.Inv := by
  unfold State.Inv
  rw [accept_archived]
  by_cases hd : ∃ d, (accept me contacts now st w).2 = .delivered d
  · obtain ⟨d, hd⟩ := hd
    obtain ⟨hr, hin, -⟩ := accept_delivered hd
    rw [hin]
    exact ordered_snoc.mpr ⟨hi, Core.receive_in_order (S := scheme) hr, by simp [Entry.first, Entry.next]⟩
  · rw [accept_inbox_of_not_delivered (fun d h => hd ⟨d, h⟩)]
    exact hi

theorem release_inv {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} :
    ∀ (fuel : Nat) {st : State}, st.Inv → (release me contacts now fuel st).1.Inv
  | 0, _, hi => hi
  | fuel + 1, st, hi => by
    unfold release
    split
    · exact hi
    · rename_i h _
      have hi' := accept_inv (me := me) (contacts := contacts) (now := now) (w := h.wire)
        (st := { st with held := st.held.erase h }) hi
      generalize accept me contacts now { st with held := st.held.erase h } h.wire = r at hi' ⊢
      obtain ⟨st', dec⟩ := r
      cases dec <;> exact release_inv fuel hi'

theorem receiveOne_inv {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State} {w : List UInt8}
    (hi : st.Inv) : (receiveOne me contacts now st w).1.Inv := by
  have hi' := accept_inv (me := me) (contacts := contacts) (now := now) (w := w) hi
  unfold receiveOne
  generalize accept me contacts now st w = r at hi' ⊢
  obtain ⟨st', dec⟩ := r
  cases dec
  · exact release_inv _ hi'
  · exact hi'
  · exact hi'

/-- What a skip means: some message from `f` is held beyond the number expected, and the inbox
    records the gap from that number to the lowest held one. -/
theorem skipGap_eq_some {st : State} {contacts : List Contact} {f : List UInt8} {st' : State}
    {a j : Nat} (h : st.skipGap contacts f = some (st', a, j)) :
    a = st.next f ∧ a < j ∧ st'.inbox = st.inbox ++ [.skip (senderName contacts f) f a j] ∧
      st'.held = st.held ∧ st'.sent = st.sent ∧ st'.outbox = st.outbox ∧ st'.archived = st.archived := by
  unfold State.skipGap at h
  split at h
  · split at h
    · rename_i hlt
      cases h
      exact ⟨rfl, hlt, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

theorem skipGap_inv {st : State} {contacts : List Contact} {f : List UInt8} {st' : State} {a j : Nat}
    (hi : st.Inv) (h : st.skipGap contacts f = some (st', a, j)) : st'.Inv := by
  obtain ⟨rfl, hlt, hin, -, -, -, har⟩ := skipGap_eq_some h
  unfold State.Inv
  rw [hin, har]
  exact ordered_snoc.mpr ⟨hi, rfl, hlt⟩

theorem skip_inv {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State} {f : List UInt8}
    {r : State × (Nat × Nat) × List Delivered} (hi : st.Inv) (h : skip me contacts now st f = some r) :
    r.1.Inv := by
  unfold skip at h
  split at h
  · rename_i st' a j hs
    cases h
    exact release_inv _ (skipGap_inv hi hs)
  · cases h

theorem acceptAll_inv' (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (ws : List (List UInt8)) :
    ∀ st : State, st.Inv → (acceptAll me contacts now st ws).Inv := by
  induction ws with
  | nil => intro st hi; exact hi
  | cons w rest ih => intro st hi; exact ih _ (receiveOne_inv hi)

/-- From the empty state, the inbox is always in order: from each sender, 0, 1, …, k−1. -/
theorem acceptAll_inv (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (ws : List (List UInt8)) :
    (acceptAll me contacts now {} ws).Inv :=
  acceptAll_inv' me contacts now ws {} rfl

/-- **No replay.** From the empty state, no sender and number is ever delivered twice. -/
theorem acceptAll_nodup (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (ws : List (List UInt8)) :
    ((acceptAll me contacts now {} ws).messages.map Delivered.key).Nodup :=
  (acceptAll_inv me contacts now ws).nodup

end LeanChat.Client
