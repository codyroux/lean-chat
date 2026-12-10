import LeanChat.Protocol.Concrete
import LeanChat.Client.Contacts
import LeanChat.OpenPGP.Armor

/-!
# The client's state, and accepting a message (`docs/PLAN.md` §2.3, §10.1, §10.5)

A profile's state is its inbox, the messages it holds because they arrived early, the sequence
numbers it uses for its own messages (D8), and its outbox (D11). The oldest inbox entries can be
archived (`State.archive`, D12): they leave the inbox, and `archived` keeps, per stream, the number
they reached.

**Messages come in streams** (D26, Stage 47): a stream is the messages from one sender's key to one
of our keys, `(fromFpr, toFpr)`. A profile that rotated reads with its current key and its former
ones, and each contact numbers its messages to each of our keys from 0, so each stream is numbered,
held, skipped and archived on its own, as the run (`Security.nextOf evs b a`) counts them.

**The inbox is a list of entries**: a delivered message, or a gap the user accepted (`Entry.skip`,
D10: "the messages of this stream numbered `first` to `upto − 1` never arrived"). **The number
expected next in each stream is read from the inbox** (`State.next t f`, for our key `t` and the
sender `f`): one past the last entry of that stream, or `archived` if the inbox has none. The inbox
is the one file a delivery or a skip writes, so the counters can never disagree with it, even after
a crash.

`accept` is the one way a message gets delivered: it runs `Protocol.Concrete.receive` with our key
`me`, against the contacts and `State.next` for that key, and on success appends the message to the
inbox. A message that is `early` (its number is ahead of the one expected) and passes checks 1–5 is
**held**, up to `maxHeldPerSender` per stream. `release` retries, with `accept`, the held messages
for our key whose turn has come, so a held message is delivered only by the same checks as any
other; one that fails is reported (`Released.rejected`, D27), never dropped silently. `receiveOne` is
`accept` then `release`. `skip` accepts the gap before the lowest held message of a stream
(`State.skipGap`), then releases.

Proved:
* `inbox_in_order`: in a state with the invariant `State.Inv`, the entries of each stream cover
  the numbers from `archived` up to `State.next`, each once, in that order: every number is a
  delivered message or inside a gap the user accepted;
* `archive_next`, `archive_inv`: archiving changes no counter and keeps the invariant;
* `accept_inv`, `release_inv`, `receiveOne_inv`, `skipGap_inv`, `skip_inv`: every step keeps the
  invariant;
* `Inv.nodup`: no `(sender, receiving key, seq)` is delivered twice: no replay;
* `acceptAll_inv`, `acceptAll_nodup`: from the empty state, for any sequence of messages;
* `accept_next_other`, `release_next_other`: receiving with one key changes no counter of another;
* `release_accounted` (D27): every held message is still held after `release`, or reported (delivered
  or rejected), or its number is in the inbox already;
* `release_other_key`: `release` with one key leaves the messages held for another key alone.

The store checks the invariant when it loads the inbox.
-/

namespace LeanChat.Client

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-- A delivered message: the sender's contact name, the envelope, and the receiver's clock when it
    was accepted (check 7). -/
structure Delivered where
  sender : String
  env : ByteEnvelope
  receivedAt : Nat := 0
  deriving Repr, DecidableEq, Inhabited

/-- A stream (D26): messages from the sender's key `.1` to our key `.2`. -/
abbrev StreamKey := List UInt8 × List UInt8

/-- What identifies a message for replay protection: its stream and sequence number. -/
def Delivered.key (d : Delivered) : List UInt8 × List UInt8 × Nat := (d.env.fromFpr, d.env.toFpr, d.env.seq)

/-- An entry of the inbox. -/
inductive Entry where
  | message (d : Delivered)
  /-- The user accepted that `sender`'s messages to our key `toFpr` numbered `first` to `upto − 1`
      never arrived. -/
  | skip (sender : String) (fromFpr toFpr : List UInt8) (first upto : Nat)
  deriving Repr, DecidableEq, Inhabited

def Entry.fromFpr : Entry → List UInt8
  | .message d => d.env.fromFpr
  | .skip _ f _ _ _ => f

def Entry.toFpr : Entry → List UInt8
  | .message d => d.env.toFpr
  | .skip _ _ t _ _ => t

/-- The stream an entry belongs to. -/
def Entry.stream (e : Entry) : StreamKey := (e.fromFpr, e.toFpr)

/-- The first number an entry covers. -/
def Entry.first : Entry → Nat
  | .message d => d.env.seq
  | .skip _ _ _ a _ => a

/-- The number expected after an entry. -/
def Entry.next : Entry → Nat
  | .message d => d.env.seq + 1
  | .skip _ _ _ _ j => j

/-- The numbers an entry covers: a message its own, a skip the gap. -/
def Entry.covers (e : Entry) : List Nat := List.range' e.first (e.next - e.first)

def Entry.message? : Entry → Option Delivered
  | .message d => some d
  | .skip .. => none

/-- A message that arrived early, kept to be retried: its sender, the key of ours it was sealed to,
    its number, its bytes. -/
structure Held where
  fromFpr : List UInt8
  toFpr : List UInt8
  seq : Nat
  wire : List UInt8
  deriving Repr, DecidableEq, Inhabited

def Held.stream (h : Held) : StreamKey := (h.fromFpr, h.toFpr)

/-- A message composed and not yet acknowledged by the server: the recipient, its contact name, its
    number, the message armored. -/
structure Outgoing where
  to : List UInt8
  name : String
  seq : Nat
  message : String
  deriving Repr, DecidableEq, Inhabited

/-- A number per stream (D12: where its archived entries stopped). Absent means 0. -/
structure Archived where
  entries : List (StreamKey × Nat) := []
  deriving Repr, DecidableEq, Inhabited

def Archived.get (c : Archived) (s : StreamKey) : Nat :=
  ((c.entries.find? (·.1 == s)).map (·.2)).getD 0

def Archived.set (c : Archived) (s : StreamKey) (n : Nat) : Archived :=
  ⟨(s, n) :: c.entries.filter (·.1 != s)⟩

theorem Archived.get_set (c : Archived) (s g : StreamKey) (n : Nat) :
    (c.set s n).get g = if g = s then n else c.get g := by
  split
  · subst_vars; simp [get, set]
  · rename_i h
    have hfg : (s == g) = false := by simpa using Ne.symm h
    simp only [get, set, List.find?_cons, hfg]
    congr 2
    induction c.entries with
    | nil => rfl
    | cons x xs ih =>
      by_cases hx : x.1 = s <;> by_cases hg : x.1 = g <;> simp_all

structure State where
  inbox : List Entry := []
  held : List Held := []
  /-- For each recipient, the number our next message to it carries. -/
  sent : Counters := {}
  /-- Messages composed but not yet accepted by the server, oldest first. -/
  outbox : List Outgoing := []
  /-- For each stream, the number its archived entries reached (D12). -/
  archived : Archived := {}
  deriving Repr, DecidableEq, Inhabited

/-- The number expected in stream `s` after the entries `l`, starting from `base`: one past the last
    entry of `s`. -/
def nextAfter (base : Archived) (l : List Entry) (s : StreamKey) : Nat :=
  l.foldl (fun n e => if e.stream = s then e.next else n) (base.get s)

/-- The number expected next from `f` by our key `t`. -/
def State.next (st : State) (t f : List UInt8) : Nat := nextAfter st.archived st.inbox (f, t)

/-- The delivered messages, in order. -/
def State.messages (st : State) : List Delivered := st.inbox.filterMap Entry.message?

inductive Decision where
  | delivered (d : Delivered)
  /-- Early, so held: from `sender`, message `got` arrived but message `expected` has not. -/
  | held (sender : String) (expected got : Nat)
  | rejected (r : Rejection)
  deriving Repr, DecidableEq

/-- The message a decision shows: the delivered one, if any. -/
def Decision.shown : Decision → List Delivered
  | .delivered d => [d]
  | _ => []

/-- What happened to a held message when it was retried (D27): delivered, or rejected with the
    reason. Either way it is reported. -/
inductive Released where
  | delivered (h : Held) (d : Delivered)
  | rejected (h : Held) (r : Rejection)
  deriving Repr, DecidableEq

def Released.held : Released → Held
  | .delivered h _ => h
  | .rejected h _ => h

def Released.delivered? : Released → Option Delivered
  | .delivered _ d => some d
  | .rejected .. => none

/-- The messages delivered among released ones, in order. -/
def deliveredOf (l : List Released) : List Delivered := l.filterMap Released.delivered?

/-- At most this many messages are held per stream; beyond, early messages are refused. -/
def maxHeldPerSender : Nat := 1000

/-- Hold `w`, the message `e`, unless that stream's number is held already. -/
def State.hold (st : State) (e : ByteEnvelope) (w : List UInt8) : State :=
  if st.held.any (fun h => h.fromFpr == e.fromFpr && h.toFpr == e.toFpr && h.seq == e.seq) then st
  else { st with held := st.held ++ [⟨e.fromFpr, e.toFpr, e.seq, w⟩] }

/-- Receive a message with our key `me` (checks 1–6). Accepted: append it to the inbox. Early (and
    authentic): hold it. -/
def accept (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (st : State) (w : List UInt8) :
    State × Decision :=
  match receive me (pinned contacts) now (st.next (fingerprint me.pub)) w with
  | .ok e =>
    let d : Delivered := { sender := senderName contacts e.fromFpr, env := e, receivedAt := now }
    ({ st with inbox := st.inbox ++ [.message d] }, .delivered d)
  | .error (.early n m) =>
    match authenticate me (pinned contacts) w with
    | .ok e =>
      if (st.held.filter (fun h => h.fromFpr == e.fromFpr && h.toFpr == e.toFpr)).length ≥ maxHeldPerSender then
        (st, .rejected (.early n m))
      else (st.hold e w, .held (senderName contacts e.fromFpr) n m)
    | .error r => (st, .rejected r)
  | .error r => (st, .rejected r)

/-- A message held for our key `t` whose turn has come. -/
def State.ready (st : State) (t : List UInt8) : Option Held :=
  st.held.find? (fun h => h.toFpr == t && h.seq == st.next t h.fromFpr)

/-- Forget held messages whose number is in the inbox already (delivered or skipped). -/
def State.dropStale (st : State) : State :=
  { st with held := st.held.filter (fun h => decide (st.next h.toFpr h.fromFpr ≤ h.seq)) }

/-- `dropStale` for the messages held for our key `t` only. -/
def State.dropStaleFor (st : State) (t : List UInt8) : State :=
  { st with held := st.held.filter (fun h => h.toFpr != t || decide (st.next h.toFpr h.fromFpr ≤ h.seq)) }

/-- Retry the messages held for our key `me` whose turn has come, each with `accept`, at most `fuel`
    times. Each one retried is reported, delivered or rejected (D27). -/
def release (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) : Nat → State → State × List Released
  | 0, st => (st, [])
  | fuel + 1, st =>
    match st.ready (fingerprint me.pub) with
    | none => (st.dropStaleFor (fingerprint me.pub), [])
    | some h =>
      match accept me contacts now { st with held := st.held.erase h } h.wire with
      | (st', .delivered d) =>
        let r := release me contacts now fuel st'
        (r.1, .delivered h d :: r.2)
      | (st', .held _ n m) =>
        let r := release me contacts now fuel st'
        (r.1, .rejected h (.early n m) :: r.2)
      | (st', .rejected x) =>
        let r := release me contacts now fuel st'
        (r.1, .rejected h x :: r.2)

/-- Receive a message, then release the held messages that have become next. The new state, what
    happened to the message, and what happened to the held messages retried after it. -/
def receiveOne (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (st : State) (w : List UInt8) :
    State × Decision × List Released :=
  let a := accept me contacts now st w
  let r := release me contacts now a.1.held.length a.1
  (r.1, a.2, r.2)

/-- Receive messages one after the other. -/
def acceptAll (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (st : State)
    (ws : List (List UInt8)) : State :=
  ws.foldl (fun st w => (receiveOne me contacts now st w).1) st

/-- The lowest number held from `f` for our key `t`, if any. -/
def State.lowestHeld (st : State) (t f : List UInt8) : Option Nat :=
  ((st.held.filter (fun h => h.fromFpr == f && h.toFpr == t)).map (·.seq)).min?

/-- **Accept the gap before the lowest message held from `f` for our key `t`** (D10): the inbox
    records that the numbers from the one expected up to it never arrived. The new state, and the gap
    `[first, upto)`; nothing if no message of that stream is held beyond the number expected. -/
def State.skipGap (st : State) (contacts : List Contact) (t f : List UInt8) : Option (State × Nat × Nat) :=
  match st.lowestHeld t f with
  | some j =>
    if st.next t f < j then
      some ({ st with inbox := st.inbox ++ [.skip (senderName contacts f) f t (st.next t f) j] }, st.next t f, j)
    else none
  | none => none

/-- `skipGap` for our key `me`, then release the held messages that have become next: the new state,
    the gap, and what happened to the messages retried after it. -/
def skip (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (st : State) (f : List UInt8) :
    Option (State × (Nat × Nat) × List Released) :=
  match st.skipGap contacts (fingerprint me.pub) f with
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

/-- Streams with held messages: the sender, our key, the number expected, and how many are held. -/
def State.heldSummary (st : State) : List (List UInt8 × List UInt8 × Nat × Nat) :=
  let streams := (st.held.map (·.stream)).eraseDups
  streams.map fun (f, t) => (f, t, st.next t f, (st.held.filter (·.stream == (f, t))).length)

/-- The archived counters after `l`: each entry sets its stream's number. -/
def archiveAll (c : Archived) (l : List Entry) : Archived :=
  l.foldl (fun c e => c.set e.stream e.next) c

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

/-- Each entry starts at the number expected in its stream after `acc` and the entries before it
    (from `base`), and covers at least one number. -/
def orderedFrom (base : Archived) : List Entry → List Entry → Bool
  | _, [] => true
  | acc, e :: rest =>
    e.first == nextAfter base acc e.stream && decide (e.first < e.next) && orderedFrom base (acc ++ [e]) rest

/-- The invariant: each inbox entry starts at the number expected in its stream. -/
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

variable {base : Archived}

theorem nextAfter_append (l : List Entry) (e : Entry) (s : StreamKey) :
    nextAfter base (l ++ [e]) s = if e.stream = s then e.next else nextAfter base l s := by
  simp [nextAfter, List.foldl_append]

@[simp] theorem nextAfter_nil (s : StreamKey) : nextAfter base [] s = base.get s := rfl

theorem archiveAll_get (c : Archived) (l : List Entry) (s : StreamKey) :
    (archiveAll c l).get s = nextAfter c l s := by
  induction l generalizing c with
  | nil => rfl
  | cons e l ih =>
    simp only [archiveAll, List.foldl_cons] at ih ⊢
    rw [ih, nextAfter, nextAfter, List.foldl_cons, Archived.get_set]
    by_cases h : e.stream = s
    · simp [h]
    · have : s ≠ e.stream := fun e' => h e'.symm
      simp [h, this]

theorem nextAfter_append_list (c : Archived) (l m : List Entry) (s : StreamKey) :
    nextAfter c (l ++ m) s = nextAfter (archiveAll c l) m s := by
  simp only [nextAfter, List.foldl_append]
  rw [← nextAfter, ← archiveAll_get]

theorem orderedFrom_append (acc l : List Entry) (e : Entry) :
    orderedFrom base acc (l ++ [e]) =
      (orderedFrom base acc l &&
        (e.first == nextAfter base (acc ++ l) e.stream && decide (e.first < e.next))) := by
  induction l generalizing acc with
  | nil => simp [orderedFrom]
  | cons x xs ih =>
    simp only [List.cons_append, orderedFrom, ih, List.append_assoc, List.nil_append, Bool.and_assoc]

theorem ordered_snoc {l : List Entry} {e : Entry} :
    orderedFrom base [] (l ++ [e]) = true ↔
      orderedFrom base [] l = true ∧ e.first = nextAfter base l e.stream ∧ e.first < e.next := by
  rw [orderedFrom_append]; simp

theorem orderedFrom_append_list (c : Archived) (l m : List Entry) :
    orderedFrom c [] (l ++ m) = (orderedFrom c [] l && orderedFrom (archiveAll c l) [] m) := by
  induction m using snoc_induction with
  | nil => simp [orderedFrom]
  | append_singleton m e ih =>
    rw [← List.append_assoc, orderedFrom_append, ih, orderedFrom_append, List.nil_append, List.nil_append,
      nextAfter_append_list c l m, Bool.and_assoc]

/-- Each stream's number only grows along an ordered list. -/
theorem ordered_ge {l : List Entry} (h : orderedFrom base [] l = true) (s : StreamKey) :
    base.get s ≤ nextAfter base l s := by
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

/-- **In order, without gaps**: the entries of stream `s` cover the numbers from `base` to the one
    expected next, each once, in order. -/
theorem ordered_covers {l : List Entry} (h : orderedFrom base [] l = true) (s : StreamKey) :
    (l.filter (·.stream == s)).flatMap Entry.covers =
      List.range' (base.get s) (nextAfter base l s - base.get s) := by
  induction l using snoc_induction with
  | nil => simp
  | append_singleton l e ih =>
    obtain ⟨hl, hfirst, hlt⟩ := ordered_snoc.mp h
    rw [List.filter_append, List.flatMap_append, ih hl, nextAfter_append]
    by_cases hf : e.stream = s
    · subst hf
      have hge := ordered_ge hl e.stream
      have hc : e.covers = List.range' (nextAfter base l e.stream) (e.next - nextAfter base l e.stream) := by
        simp [Entry.covers, hfirst]
      simp only [beq_self_eq_true, List.filter_cons_of_pos, List.filter_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, hc, ↓reduceIte]
      exact range'_append_range' hge (by omega)
    · simp [hf]

theorem ordered_seq_lt {l : List Entry} (h : orderedFrom base [] l = true) {d : Delivered}
    (hd : Entry.message d ∈ l) : d.env.seq < nextAfter base l (d.env.fromFpr, d.env.toFpr) := by
  have hs := ordered_covers h (d.env.fromFpr, d.env.toFpr)
  have hm : d.env.seq ∈ (l.filter (·.stream == (d.env.fromFpr, d.env.toFpr))).flatMap Entry.covers :=
    List.mem_flatMap.mpr ⟨.message d, List.mem_filter.mpr ⟨hd, by simp [Entry.stream, Entry.fromFpr, Entry.toFpr]⟩,
      by simp [Entry.covers, Entry.first, Entry.next]⟩
  rw [hs] at hm
  have := (List.mem_range'_1.mp hm).2
  have := ordered_ge h (d.env.fromFpr, d.env.toFpr)
  omega

theorem ordered_nodup {l : List Entry} (h : orderedFrom base [] l = true) :
    ((l.filterMap Entry.message?).map Delivered.key).Nodup := by
  induction l using snoc_induction with
  | nil => exact List.nodup_nil
  | append_singleton l e ih =>
    obtain ⟨hl, hfirst, -⟩ := ordered_snoc.mp h
    cases e with
    | skip sender f t a j =>
      have hfm : (l ++ [Entry.skip sender f t a j]).filterMap Entry.message? = l.filterMap Entry.message? := by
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
        simp only [Entry.first, Entry.stream, Entry.fromFpr, Entry.toFpr] at hfirst
        rw [hkey.1, hkey.2.1, hkey.2.2, ← hfirst] at this
        exact Nat.lt_irrefl _ this

/-- **The order of the inbox**: in a state with the invariant, the entries of each stream (sender
    `f`, our key `t`) cover the numbers from where its archived entries stopped up to the one
    expected next, each once, in that order: every number is a message delivered, or inside a gap
    the user accepted. Without archived entries, that is 0, 1, …, k−1
    (`inbox_in_order_of_unarchived`). -/
theorem inbox_in_order {st : State} (hi : st.Inv) (t f : List UInt8) :
    (st.inbox.filter (·.stream == (f, t))).flatMap Entry.covers =
      List.range' (st.archived.get (f, t)) (st.next t f - st.archived.get (f, t)) :=
  ordered_covers hi (f, t)

theorem inbox_in_order_of_unarchived {st : State} (hi : st.Inv) (ha : st.archived = {}) (t f : List UInt8) :
    (st.inbox.filter (·.stream == (f, t))).flatMap Entry.covers = List.range (st.next t f) := by
  rw [inbox_in_order hi, ha, List.range_eq_range']
  simp [Archived.get]

/-- **Archiving changes no counter.** -/
theorem archive_next (st : State) (n : Nat) (t f : List UInt8) : (st.archive n).1.next t f = st.next t f := by
  simp only [State.archive, State.next]
  rw [← nextAfter_append_list, List.take_append_drop]

/-- **Archiving keeps the invariant.** -/
theorem archive_inv {st : State} (hi : st.Inv) (n : Nat) : (st.archive n).1.Inv := by
  unfold State.Inv at hi ⊢
  simp only [State.archive]
  rw [← List.take_append_drop n st.inbox, orderedFrom_append_list] at hi
  exact (Bool.and_eq_true _ _ ▸ hi).2

/-- **No replay**: in a state with the invariant, no message (stream and number) is delivered twice. -/
theorem State.Inv.nodup {st : State} (hi : st.Inv) : (st.messages.map Delivered.key).Nodup :=
  ordered_nodup hi

/-- The counters depend on the inbox and the archived numbers only. -/
theorem State.next_congr {st st' : State} (hin : st'.inbox = st.inbox) (har : st'.archived = st.archived)
    (t f : List UInt8) : st'.next t f = st.next t f := by
  simp [State.next, hin, har]

/-- A message accepted with our key `me` is addressed to it. -/
theorem receive_toFpr {me : SecretKeyBlock} {cs : Contacts} {now : Nat} {next : List UInt8 → Nat}
    {w : List UInt8} {e : ByteEnvelope} (h : receive me cs now next w = .ok e) :
    e.toFpr = fingerprint me.pub :=
  Core.receive_addressed_to_us (S := scheme) h

/-- What a delivery means: the message passed checks 1–6 against the state's counters for our key,
    is addressed to that key, and is appended to the inbox. -/
theorem accept_delivered {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State} {w : List UInt8}
    {d : Delivered} (h : (accept me contacts now st w).2 = .delivered d) :
    receive me (pinned contacts) now (st.next (fingerprint me.pub)) w = .ok d.env ∧
      (accept me contacts now st w).1.inbox = st.inbox ++ [.message d] ∧ d.receivedAt = now ∧
      d.env.toFpr = fingerprint me.pub := by
  unfold accept at h ⊢
  split at h
  · rename_i e he
    cases h
    simp [he, receive_toFpr he]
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

/-- Receiving keeps every message held before. -/
theorem accept_held_mem {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State} {w : List UInt8}
    {h : Held} (hh : h ∈ st.held) : h ∈ (accept me contacts now st w).1.held := by
  unfold accept
  split
  · exact hh
  · split
    · split
      · exact hh
      · simp only [State.hold]; split
        · exact hh
        · exact List.mem_append_left _ hh
    · exact hh
  · exact hh

/-- **Receiving with one key changes no counter of another.** -/
theorem accept_next_other {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State}
    {w : List UInt8} {t : List UInt8} (ht : t ≠ fingerprint me.pub) (f : List UInt8) :
    (accept me contacts now st w).1.next t f = st.next t f := by
  by_cases hd : ∃ d, (accept me contacts now st w).2 = .delivered d
  · obtain ⟨d, hd⟩ := hd
    obtain ⟨-, hin, -, hto⟩ := accept_delivered hd
    simp only [State.next, hin, accept_archived, nextAfter_append, Entry.stream, Entry.fromFpr,
      Entry.toFpr, hto, Prod.mk.injEq]
    split
    · rename_i h; exact absurd h.2.symm ht
    · rfl
  · exact State.next_congr (accept_inbox_of_not_delivered (fun d h => hd ⟨d, h⟩)) (accept_archived ..) t f

theorem accept_inv {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State} {w : List UInt8}
    (hi : st.Inv) : (accept me contacts now st w).1.Inv := by
  unfold State.Inv
  rw [accept_archived]
  by_cases hd : ∃ d, (accept me contacts now st w).2 = .delivered d
  · obtain ⟨d, hd⟩ := hd
    obtain ⟨hr, hin, -, hto⟩ := accept_delivered hd
    rw [hin]
    have hseq := Core.receive_in_order (S := scheme) hr
    refine ordered_snoc.mpr ⟨hi, ?_, by simp [Entry.first, Entry.next]⟩
    simp only [Entry.first, Entry.stream, Entry.fromFpr, Entry.toFpr, hto]
    exact hseq
  · rw [accept_inbox_of_not_delivered (fun d h => hd ⟨d, h⟩)]
    exact hi

theorem ready_eq_some {st : State} {t : List UInt8} {h : Held} (hr : st.ready t = some h) :
    h ∈ st.held ∧ h.toFpr = t ∧ h.seq = st.next t h.fromFpr := by
  unfold State.ready at hr
  have hp := List.find?_some hr
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  exact ⟨List.mem_of_find?_eq_some hr, hp.1, hp.2⟩

theorem dropStaleFor_next (st : State) (t t' f : List UInt8) : (st.dropStaleFor t).next t' f = st.next t' f := rfl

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

/-- **`release` with one key changes no counter of another key, and leaves the messages held for
    another key alone.** -/
theorem release_other_key {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {t : List UInt8}
    (ht : t ≠ fingerprint me.pub) :
    ∀ (fuel : Nat) (st : State),
      (∀ f, (release me contacts now fuel st).1.next t f = st.next t f) ∧
      ∀ h ∈ st.held, h.toFpr = t → h ∈ (release me contacts now fuel st).1.held
  | 0, st => ⟨fun _ => rfl, fun _ hh _ => hh⟩
  | fuel + 1, st => by
    unfold release
    split
    · refine ⟨fun _ => rfl, fun h hh hto => ?_⟩
      simp only [State.dropStaleFor, List.mem_filter]
      refine ⟨hh, ?_⟩
      have : (h.toFpr != fingerprint me.pub) = true := by simpa [hto] using ht
      simp [this]
    · rename_i h0 hr
      obtain ⟨-, hto0, -⟩ := ready_eq_some hr
      have key : ∀ st' : State, (∀ f, st'.next t f = st.next t f) →
          (∀ h ∈ st.held, h.toFpr = t → h ∈ st'.held) →
          (∀ f, (release me contacts now fuel st').1.next t f = st.next t f) ∧
            ∀ h ∈ st.held, h.toFpr = t → h ∈ (release me contacts now fuel st').1.held := by
        intro st' hn hh
        obtain ⟨ih1, ih2⟩ := release_other_key ht fuel st'
        exact ⟨fun f => (ih1 f).trans (hn f), fun h hm hto => ih2 h (hh h hm hto) hto⟩
      have hn : ∀ f, (accept me contacts now { st with held := st.held.erase h0 } h0.wire).1.next t f =
          st.next t f := fun f => accept_next_other ht f
      have hh : ∀ h ∈ st.held, h.toFpr = t →
          h ∈ (accept me contacts now { st with held := st.held.erase h0 } h0.wire).1.held := by
        intro h hm hto
        apply accept_held_mem
        have hne : h ≠ h0 := by rintro rfl; exact ht (hto.symm.trans hto0)
        exact (List.mem_erase_of_ne hne).mpr hm
      generalize accept me contacts now { st with held := st.held.erase h0 } h0.wire = r at hn hh ⊢
      obtain ⟨st', dec⟩ := r
      cases dec <;> exact key st' hn hh

/-- **No held message is lost unreported** (D27): after `release`, each message held before is still
    held, or was reported (delivered or rejected), or its number is in the inbox already (a message
    with that number was delivered, or the user skipped it). -/
theorem release_accounted {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} :
    ∀ (fuel : Nat) (st : State), ∀ h ∈ st.held,
      h ∈ (release me contacts now fuel st).1.held ∨
      (∃ x ∈ (release me contacts now fuel st).2, x.held = h) ∨
      h.seq < (release me contacts now fuel st).1.next h.toFpr h.fromFpr
  | 0, _, _, hh => .inl hh
  | fuel + 1, st, h, hh => by
    unfold release
    split
    · simp only [State.dropStaleFor, List.mem_filter]
      by_cases hk : (h.toFpr != fingerprint me.pub || decide (st.next h.toFpr h.fromFpr ≤ h.seq)) = true
      · exact .inl ⟨hh, hk⟩
      · right; right
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, not_or, Decidable.not_not,
          Nat.not_le] at hk
        exact hk.2
    · rename_i h0 hr
      by_cases he : h = h0
      · subst he
        right; left
        generalize accept me contacts now { st with held := st.held.erase h } h.wire = r
        obtain ⟨st', dec⟩ := r
        cases dec <;> exact ⟨_, List.mem_cons_self .., rfl⟩
      · have hm : h ∈ (accept me contacts now { st with held := st.held.erase h0 } h0.wire).1.held :=
          accept_held_mem ((List.mem_erase_of_ne he).mpr hh)
        generalize accept me contacts now { st with held := st.held.erase h0 } h0.wire = r at hm ⊢
        obtain ⟨st', dec⟩ := r
        cases dec <;>
        · rcases release_accounted fuel st' h hm with h1 | ⟨x, hx, hxh⟩ | h3
          · exact .inl h1
          · exact .inr (.inl ⟨x, List.mem_cons_of_mem _ hx, hxh⟩)
          · exact .inr (.inr h3)

theorem receiveOne_inv {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State} {w : List UInt8}
    (hi : st.Inv) : (receiveOne me contacts now st w).1.Inv :=
  release_inv _ (accept_inv hi)

/-- What a skip means: some message of the stream is held beyond the number expected, and the inbox
    records the gap from that number to the lowest held one. -/
theorem skipGap_eq_some {st : State} {contacts : List Contact} {t f : List UInt8} {st' : State}
    {a j : Nat} (h : st.skipGap contacts t f = some (st', a, j)) :
    a = st.next t f ∧ a < j ∧ st'.inbox = st.inbox ++ [.skip (senderName contacts f) f t a j] ∧
      st'.held = st.held ∧ st'.sent = st.sent ∧ st'.outbox = st.outbox ∧ st'.archived = st.archived := by
  unfold State.skipGap at h
  split at h
  · split at h
    · rename_i hlt
      cases h
      exact ⟨rfl, hlt, rfl, rfl, rfl, rfl, rfl⟩
    · cases h
  · cases h

theorem skipGap_inv {st : State} {contacts : List Contact} {t f : List UInt8} {st' : State} {a j : Nat}
    (hi : st.Inv) (h : st.skipGap contacts t f = some (st', a, j)) : st'.Inv := by
  obtain ⟨rfl, hlt, hin, -, -, -, har⟩ := skipGap_eq_some h
  unfold State.Inv
  rw [hin, har]
  exact ordered_snoc.mpr ⟨hi, rfl, hlt⟩

/-- A skip in one stream changes no counter of another key. -/
theorem skipGap_next_other {st : State} {contacts : List Contact} {t f : List UInt8} {st' : State}
    {a j : Nat} (h : st.skipGap contacts t f = some (st', a, j)) {t' : List UInt8} (ht : t' ≠ t)
    (f' : List UInt8) : st'.next t' f' = st.next t' f' := by
  obtain ⟨-, -, hin, -, -, -, har⟩ := skipGap_eq_some h
  simp only [State.next, hin, har, nextAfter_append, Entry.stream, Entry.fromFpr, Entry.toFpr, Prod.mk.injEq]
  split
  · rename_i h; exact absurd h.2.symm ht
  · rfl

theorem skip_inv {me : SecretKeyBlock} {contacts : List Contact} {now : Nat} {st : State} {f : List UInt8}
    {r : State × (Nat × Nat) × List Released} (hi : st.Inv) (h : skip me contacts now st f = some r) :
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

/-- From the empty state, the inbox is always in order: in each stream, 0, 1, …, k−1. -/
theorem acceptAll_inv (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (ws : List (List UInt8)) :
    (acceptAll me contacts now {} ws).Inv :=
  acceptAll_inv' me contacts now ws {} rfl

/-- **No replay.** From the empty state, no message (stream and number) is ever delivered twice. -/
theorem acceptAll_nodup (me : SecretKeyBlock) (contacts : List Contact) (now : Nat) (ws : List (List UInt8)) :
    ((acceptAll me contacts now {} ws).messages.map Delivered.key).Nodup :=
  (acceptAll_inv me contacts now ws).nodup

end LeanChat.Client
