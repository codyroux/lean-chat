import LeanChat.Protocol.Concrete

/-!
# The client's state, and accepting a message (`docs/PLAN.md` §2.3)

A profile's state is its seen-set and its inbox (every delivered message, in order). `accept` is the
one way a message gets delivered: it runs `Protocol.Concrete.receive` against the contacts and the
seen-set, and on success records the message in both.

`Client.Store` keeps this state in files; it computes the new state with `accept` and writes the
seen-set to disk **before** the inbox, and both before showing the message.

Proved, for every sequence of messages accepted from the empty state (`acceptAll`):
* `acceptAll_inv`: the seen-set contains every delivered message's sender and id;
* `acceptAll_nodup`: no `(sender, id)` is delivered twice: no replay.

Each step (`accept_inv`, `accept_nodup`) assumes only that the state it starts from has the
invariant, which is what the store checks when it loads the files.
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

/-- What identifies a message for replay protection. -/
def Delivered.key (d : Delivered) : List UInt8 × List UInt8 := (d.env.fromFpr, d.env.msgId)

structure State where
  seen : SeenSet := {}
  inbox : List Delivered := []
  deriving Repr, DecidableEq, Inhabited

inductive Decision where
  | delivered (d : Delivered)
  | rejected (r : Rejection)
  deriving Repr, DecidableEq

/-- Receive a message (checks 1–6) and, if it is accepted, record it in the seen-set and the inbox. -/
def accept (me : SecretKeyBlock) (contacts : List Contact) (st : State) (w : List UInt8) : State × Decision :=
  match receive me (pinned contacts) st.seen w with
  | .ok e =>
    let d : Delivered := ⟨senderName contacts e.fromFpr, e⟩
    ({ seen := st.seen.record e, inbox := st.inbox ++ [d] }, .delivered d)
  | .error r => (st, .rejected r)

/-- Accept messages one after the other. -/
def acceptAll (me : SecretKeyBlock) (contacts : List Contact) (st : State) (ws : List (List UInt8)) : State :=
  ws.foldl (fun st w => (accept me contacts st w).1) st

/-- The invariant: the seen-set contains every delivered message's sender and id. -/
def State.Inv (st : State) : Prop := ∀ d ∈ st.inbox, st.seen.contains d.env.fromFpr d.env.msgId = true

instance (st : State) : Decidable st.Inv := by unfold State.Inv; infer_instance

/-! ## Proofs -/

theorem receive_not_seen' {me : SecretKeyBlock} {cs : Contacts} {seen : SeenSet} {w : List UInt8}
    {e : ByteEnvelope} (h : receive me cs seen w = .ok e) : seen.contains e.fromFpr e.msgId = false :=
  Core.receive_not_seen (S := scheme) h

/-- Accepting only adds to the seen-set. -/
theorem accept_seen_mono {me : SecretKeyBlock} {contacts : List Contact} {st : State} {w : List UInt8}
    {f i : List UInt8} (h : st.seen.contains f i = true) : (accept me contacts st w).1.seen.contains f i = true := by
  unfold accept
  split
  · exact SeenSet.contains_of_record _ h
  · exact h

/-- What a delivery means: the message passed checks 1–6 against the seen-set before, and is in the
    seen-set after. -/
theorem accept_delivered {me : SecretKeyBlock} {contacts : List Contact} {st : State} {w : List UInt8}
    {d : Delivered} (h : (accept me contacts st w).2 = .delivered d) :
    receive me (pinned contacts) st.seen w = .ok d.env ∧
      (accept me contacts st w).1.seen.contains d.env.fromFpr d.env.msgId = true := by
  unfold accept at h ⊢
  split at h
  · rename_i e he
    cases h
    exact ⟨he, SeenSet.contains_record _ _⟩
  · cases h

theorem accept_inv {me : SecretKeyBlock} {contacts : List Contact} {st : State} {w : List UInt8}
    (hi : st.Inv) : (accept me contacts st w).1.Inv := by
  unfold accept
  split
  · rename_i e _
    intro d hd
    simp only [List.mem_append, List.mem_singleton] at hd
    rcases hd with hd | hd
    · exact SeenSet.contains_of_record _ (hi d hd)
    · subst hd; exact SeenSet.contains_record _ _
  · exact hi

theorem accept_nodup {me : SecretKeyBlock} {contacts : List Contact} {st : State} {w : List UInt8}
    (hi : st.Inv) (hn : (st.inbox.map Delivered.key).Nodup) :
    ((accept me contacts st w).1.inbox.map Delivered.key).Nodup := by
  unfold accept
  split
  · rename_i e he
    have hfresh := receive_not_seen' he
    simp only [List.map_append, List.map_cons, List.map_nil]
    refine List.nodup_append.mpr ⟨hn, List.pairwise_singleton _ _, ?_⟩
    intro k hk k' hk'
    simp only [List.mem_singleton] at hk'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hk
    subst hk'
    intro heq
    have hs := hi d hd
    simp only [Delivered.key, Prod.mk.injEq] at heq
    rw [heq.1, heq.2, hfresh] at hs
    cases hs
  · exact hn

theorem acceptAll_inv' (me : SecretKeyBlock) (contacts : List Contact) (ws : List (List UInt8)) :
    ∀ st : State, st.Inv → (st.inbox.map Delivered.key).Nodup →
      (acceptAll me contacts st ws).Inv ∧ ((acceptAll me contacts st ws).inbox.map Delivered.key).Nodup := by
  induction ws with
  | nil => intro st hi hn; exact ⟨hi, hn⟩
  | cons w rest ih =>
    intro st hi hn
    exact ih _ (accept_inv hi) (accept_nodup hi hn)

/-- From the empty state, the seen-set always contains every delivered message's sender and id. -/
theorem acceptAll_inv (me : SecretKeyBlock) (contacts : List Contact) (ws : List (List UInt8)) :
    (acceptAll me contacts {} ws).Inv :=
  (acceptAll_inv' me contacts ws {} (fun _ h => by cases h) List.nodup_nil).1

/-- **No replay.** From the empty state, no sender and id is ever delivered twice. -/
theorem acceptAll_nodup (me : SecretKeyBlock) (contacts : List Contact) (ws : List (List UInt8)) :
    ((acceptAll me contacts {} ws).inbox.map Delivered.key).Nodup :=
  (acceptAll_inv' me contacts ws {} (fun _ h => by cases h) List.nodup_nil).2

end LeanChat.Client
