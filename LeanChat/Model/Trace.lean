import LeanChat.Model.Symbolic

/-!
# Traces (`docs/PLAN.md` §6.2, Stage 25)

The possible runs of lean-chat against an attacker who controls the network and the server, as lists
of events (newest first), in Paulson's style. `bad` is the set of compromised agents: the attacker has
their private keys. (`spy` names the attacker as a participant; it is normally in `bad`, but nothing
depends on that.)

Events:
* `says a b x`: `x` was sent, nominally from `a` to `b`. Everything said is seen by the attacker
  (`spies`), which also delivers anything it likes.
* `sent a b n q time t`: honest `a` composed body `text t`, id `nonce n`, sequence number `q`, for
  `b`: the user's intent.
* `delivered b a n q time t at`: honest `b`'s client accepted and displayed it as from `a`, its
  clock reading `at` (check 7 compares it with the signed time `time`).
* `gen x`: the attacker invented a fresh nonce, text or session key.
* `skipped b a j`: honest `b`'s user gave up on the messages from `a` numbered below `j` that have
  not arrived (D10): `b` now expects number `j` from `a`.
* `adopted b a a'`: honest `b`'s client accepted a rotation notice naming `a'` as `a`'s successor.

Rules (`Run`):
* `fake`: the attacker sends anything it can build from what it has extracted.
* `gen`: the attacker invents a fresh value; nonces and texts are unguessable (`Model.Closure`), so
  this is how its own messages get ids and bodies.
* `send`: honest `A` runs **`Core.compose`** for `B` with a fresh id, session key and body, and its
  next number for `B`: how many messages it sent `B` before (Stage 33, D8).
* `recv`: honest `B` runs **`Core.receive`** on anything the attacker can build, with any contact
  list, at any clock reading `now` (its window `window now`, Stage 36), and the numbers it expects
  read from the trace (`nextIn`: how many messages `B` has delivered from each sender, D9).
* `oracle`: honest `A` signs anything the attacker asks for, in any context but chat (`tag (other j)`):
  the keys are used outside lean-chat too.
* `skip`: honest `B` moves the number it expects from `A` forward (Stage 32), past messages that
  never arrived.
* `rotate`: honest `A` names its successor `A'` in a rotation notice, `rotSig A A'` (Stage 43, D19):
  a signature with the rotation tag on the two agents. The attacker sees it. An honest key names
  one successor (Stage 51, D31): `A` may sign its notice again, but never name another key.
* `adopt`: honest `B` accepts a rotation notice the attacker can build, naming `A'` as `A`'s successor
  (`adopted B A A'`): what a client does when it moves a contact to a new key.

`Run` takes the receive function as a parameter so that the attack demos (`Model.Attacks`) can run a
weakened copy under the same rules; `Trace` is `Run` with `Core.receive Symbolic`, the client's code.

Proved: `honest_run_possible` (non-vacuity, via `Core.receive_compose`); `parts_spies_subset_used`
(what the attacker sees was used, so a fresh value is not seen); monotonicity of `spies` and `used`.
-/

namespace LeanChat.Model

open Set Protocol Sym

inductive Event where
  | says (a b : Agent) (x : Msg)
  | sent (a b : Agent) (id seq time t : Nat)
  | delivered (b a : Agent) (id seq time t «at» : Nat)
  | gen (x : Msg)
  | skipped (b a : Agent) (upto : Nat)
  | adopted (b a a' : Agent)
  deriving DecidableEq, Inhabited

def Event.toString : Event → String
  | .says a b x => s!"says ({a}) ({b}) {x}"
  | .sent a b n q time t => s!"sent ({a}) ({b}) id {n}, seq {q}, time {time}, text {t}"
  | .delivered b a n q time t now => s!"delivered ({b}) ({a}) id {n}, seq {q}, time {time}, text {t}, at {now}"
  | .gen x => s!"gen {x}"
  | .skipped b a j => s!"skipped ({b}) ({a}) up to {j}"
  | .adopted b a a' => s!"adopted ({b}) ({a}) → ({a'})"

instance : ToString Event := ⟨Event.toString⟩
instance : Repr Event := ⟨fun ev _ => ev.toString⟩

/-- What the attacker knows before anything happens: every public key, and the private keys of
    compromised agents. -/
def initSpies (bad : Set Agent) : Set Msg := fun x =>
  (∃ a, x = .key (.pubEK a)) ∨ (∃ a, x = .key (.pubSK a)) ∨
    (∃ a, a ∈ bad ∧ (x = .key (.priEK a) ∨ x = .key (.priSK a)))

/-- What the attacker has seen. -/
def spies (bad : Set Agent) : List Event → Set Msg
  | [] => initSpies bad
  | .says _ _ x :: evs => insert x (spies bad evs)
  | .gen x :: evs => insert x (spies bad evs)
  | _ :: evs => spies bad evs

/-- A long-term key (not a session key). -/
def Key.LongTerm : Key → Prop
  | .sess _ => False
  | _ => True

/-- Every value used so far: the long-term keys, and all parts of every event. -/
def used : List Event → Set Msg
  | [] => fun x => ∃ k, x = .key k ∧ k.LongTerm
  | .says _ _ x :: evs => parts {x} ∪ used evs
  | .sent _ _ n _ _ t :: evs => insert (.nonce n) (insert (.text t) (used evs))
  | .delivered _ _ n _ _ t _ :: evs => insert (.nonce n) (insert (.text t) (used evs))
  | .gen x :: evs => parts {x} ∪ used evs
  | .skipped .. :: evs => used evs
  | .adopted .. :: evs => used evs

/-- What the attacker may invent: an id, a body or a session key. -/
def Msg.Inventable : Msg → Prop
  | .nonce _ | .text _ | .key (.sess _) => True
  | _ => False

/-- Whether an event is a delivery by `b` of a message from `a`. -/
def isDeliveryFrom (b a : Agent) : Event → Bool
  | .delivered b' a' _ _ _ _ _ => decide (b' = b ∧ a' = a)
  | _ => false

/-- Whether an event is `b`'s delivery of message number `q` from `a`. -/
def isDeliveryOf (b a : Agent) (q : Nat) : Event → Bool
  | .delivered b' a' _ q' _ _ _ => decide (b' = b ∧ a' = a ∧ q' = q)
  | _ => false

/-- How an event changes the number `b` expects next from `a`: a delivery from `a` moves it on by
    one, a skip sets it. -/
def nextStep (b a : Agent) (n : Nat) : Event → Nat
  | .delivered b' a' _ _ _ _ _ => if b' = b ∧ a' = a then n + 1 else n
  | .skipped b' a' j => if b' = b ∧ a' = a then j else n
  | _ => n

/-- The number `b` expects next from `a`, read from the trace: how many messages from `a` it has
    delivered, from the last skip on. -/
def nextIn : List Event → Agent → Agent → Nat
  | [], _, _ => 0
  | ev :: evs, b, a => nextStep b a (nextIn evs b a) ev

/-- The `sent` event `ev` if it is from `A` to `B`: its id, number, time and text. -/
def sentBy (A B : Agent) : Event → Option (Nat × Nat × Nat × Nat)
  | .sent a b n q time t => if a = A ∧ b = B then some (n, q, time, t) else none
  | _ => none

/-- The `delivered` event `ev` if it is `B`'s delivery from `A`: its id, number, time and text. -/
def deliveredFrom (B A : Agent) : Event → Option (Nat × Nat × Nat × Nat)
  | .delivered b a n q time t _ => if b = B ∧ a = A then some (n, q, time, t) else none
  | _ => none

/-- What `A` sent to `B`, oldest first: id, number, time and text of each message. -/
def sentSeq (evs : List Event) (A B : Agent) : List (Nat × Nat × Nat × Nat) :=
  evs.reverse.filterMap (sentBy A B)

/-- What `B` delivered as from `A`, oldest first, in the same form. -/
def deliveredSeq (evs : List Event) (B A : Agent) : List (Nat × Nat × Nat × Nat) :=
  evs.reverse.filterMap (deliveredFrom B A)

/-- A rotation notice: `a` names `a'` as its successor (D19). -/
def rotSig (a a' : Agent) : Msg := .sign a ⦃.tag .rotate, ⦃.agent a, .agent a'⦄⦄

/-- A receive function, as `Core.receive Symbolic` is: our key, contacts, clock window, counters,
    message. -/
abbrev Receiver :=
  Agent → (Agent → Option Agent) → (Nat → Timeliness) → (Agent → Nat) → Msg → Except Rejection Env

/-- The runs of the protocol whose clients receive with `rcv`. -/
inductive Run (rcv : Receiver) (bad : Set Agent) : List Event → Prop
  | nil : Run rcv bad []
  | fake {evs : List Event} {B : Agent} {X : Msg} :
      Run rcv bad evs → X ∈ synth (analz (spies bad evs)) → Run rcv bad (.says .spy B X :: evs)
  | gen {evs : List Event} {x : Msg} :
      Run rcv bad evs → x.Inventable → x ∉ used evs → Run rcv bad (.gen x :: evs)
  | send {evs : List Event} {A B : Agent} {n q time k t : Nat} {X : Msg} :
      Run rcv bad evs → A ∉ bad →
      Msg.nonce n ∉ used evs → Msg.key (.sess k) ∉ used evs → Msg.text t ∉ used evs →
      q = (sentSeq evs A B).length →
      Core.compose Symbolic A B n q time k t = .ok X →
      Run rcv bad (.says A B X :: .sent A B n q time t :: evs)
  | recv {evs : List Event} {B : Agent} {contacts : Agent → Option Agent} {X : Msg} {e : Env}
      {now : Nat} :
      Run rcv bad evs → B ∉ bad → X ∈ synth (analz (spies bad evs)) →
      rcv B contacts (window now) (nextIn evs B) X = .ok e →
      Run rcv bad (.delivered B e.fromFpr e.msgId e.seq e.timestamp e.body now :: evs)
  | oracle {evs : List Event} {A : Agent} {j : Nat} {X : Msg} :
      Run rcv bad evs → A ∉ bad → X ∈ synth (analz (spies bad evs)) →
      Run rcv bad (.says A .spy (.sign A ⦃.tag (.other j), X⦄) :: evs)
  | skip {evs : List Event} {B A : Agent} {j : Nat} :
      Run rcv bad evs → B ∉ bad → nextIn evs B A < j → Run rcv bad (.skipped B A j :: evs)
  | rotate {evs : List Event} {A A' : Agent} :
      Run rcv bad evs → A ∉ bad →
      (∀ A'', Event.says A .spy (rotSig A A'') ∈ evs → A'' = A') →
      Run rcv bad (.says A .spy (rotSig A A') :: evs)
  | adopt {evs : List Event} {B A A' : Agent} :
      Run rcv bad evs → B ∉ bad → rotSig A A' ∈ synth (analz (spies bad evs)) →
      Run rcv bad (.adopted B A A' :: evs)

/-- The runs of lean-chat: clients receive with `Core.receive`, the client's own code. -/
abbrev Trace (bad : Set Agent) : List Event → Prop := Run (Core.receive Symbolic) bad

variable {bad : Set Agent} {evs : List Event}

/-! ## Basic facts -/

@[simp] theorem Key.longTerm_sess (n : Nat) : ¬ (Key.sess n).LongTerm := id

@[simp] theorem mem_used_nil {x : Msg} : x ∈ used [] ↔ ∃ k, x = .key k ∧ k.LongTerm := Iff.rfl

@[simp] theorem used_says (a b : Agent) (x : Msg) :
    used (.says a b x :: evs) = parts {x} ∪ used evs := rfl
@[simp] theorem used_gen (x : Msg) : used (.gen x :: evs) = parts {x} ∪ used evs := rfl
@[simp] theorem used_sent (a b : Agent) (n q time t : Nat) :
    used (.sent a b n q time t :: evs) = insert (.nonce n) (insert (.text t) (used evs)) := rfl
@[simp] theorem used_delivered (b a : Agent) (n q time t now : Nat) :
    used (.delivered b a n q time t now :: evs) = insert (.nonce n) (insert (.text t) (used evs)) := rfl

@[simp] theorem spies_nil : spies bad [] = initSpies bad := rfl
@[simp] theorem spies_says (a b : Agent) (x : Msg) :
    spies bad (.says a b x :: evs) = insert x (spies bad evs) := rfl
@[simp] theorem spies_gen (x : Msg) : spies bad (.gen x :: evs) = insert x (spies bad evs) := rfl
@[simp] theorem spies_sent (a b : Agent) (n q time t : Nat) :
    spies bad (.sent a b n q time t :: evs) = spies bad evs := rfl
@[simp] theorem spies_delivered (b a : Agent) (n q time t now : Nat) :
    spies bad (.delivered b a n q time t now :: evs) = spies bad evs := rfl

theorem spies_mono (ev : Event) : spies bad evs ⊆ spies bad (ev :: evs) := by
  cases ev <;> first | exact subset_insert _ _ | exact Subset.refl _

theorem used_mono (ev : Event) : used evs ⊆ used (ev :: evs) := by
  cases ev with
  | says | gen => exact subset_union_right _ _
  | sent | delivered => exact Subset.trans (subset_insert _ _) (subset_insert _ _)
  | skipped | adopted => exact Subset.refl _

/-- What the attacker sees, it sees in something used: fresh values are unseen. -/
theorem parts_spies_subset_used : parts (spies bad evs) ⊆ used evs := by
  induction evs with
  | nil =>
    intro z hz
    induction hz with
    | inj h =>
      rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, _, rfl | rfl⟩ <;> exact ⟨_, rfl, trivial⟩
    | fst _ ih | snd _ ih | body _ ih | signed _ ih => obtain ⟨_, h, _⟩ := ih; cases h
  | cons ev evs ih =>
    cases ev with
    | says _ _ x | gen x =>
      simp only [spies, used]
      rw [parts_insert]
      exact union_mono (Subset.refl _) ih
    | sent | delivered | skipped | adopted =>
      exact Subset.trans ih (used_mono _)

theorem not_mem_parts_spies_of_fresh {x : Msg} (h : x ∉ used evs) : x ∉ parts (spies bad evs) :=
  fun hx => h (parts_spies_subset_used hx)

theorem not_mem_analz_spies_of_fresh {x : Msg} (h : x ∉ used evs) : x ∉ analz (spies bad evs) :=
  fun hx => h (parts_spies_subset_used (analz_subset_parts hx))

@[simp] theorem nextIn_nil (b a : Agent) : nextIn [] b a = 0 := rfl

theorem nextIn_cons (ev : Event) (b a : Agent) :
    nextIn (ev :: evs) b a = nextStep b a (nextIn evs b a) ev := rfl

@[simp] theorem used_skipped (b a : Agent) (j : Nat) : used (.skipped b a j :: evs) = used evs := rfl
@[simp] theorem used_adopted (b a a' : Agent) : used (.adopted b a a' :: evs) = used evs := rfl
@[simp] theorem spies_adopted (b a a' : Agent) :
    spies bad (.adopted b a a' :: evs) = spies bad evs := rfl

/-- A rotation notice is built from public atoms around one signature. -/
theorem rotPayload_synth {H : Set Msg} (a a' : Agent) : ⦃Msg.agent a, .agent a'⦄ ∈ synth H :=
  synth.mpair (synth.agent a) (synth.agent a')
@[simp] theorem spies_skipped (b a : Agent) (j : Nat) :
    spies bad (.skipped b a j :: evs) = spies bad evs := rfl

/-! ## Non-vacuity -/

/-- The message honest `A` sends to `B`. -/
theorem trace_send {A B : Agent} (hA : A ∉ bad) (n time k t : Nat) :
    Trace bad [.says A B (sealed B k (chatSig A (encodeEnv ⟨A, B, n, 0, time, t⟩))), .sent A B n 0 time t] :=
  Run.send Run.nil hA (by rintro ⟨_, h, _⟩; cases h) (by rintro ⟨_, h, hl⟩; cases h; exact hl)
    (by rintro ⟨_, h, _⟩; cases h) rfl (compose_eq A B n 0 time k t)

/-- **The model allows an honest run**: `B` delivers what `A` sent, so the theorems about traces
    are not true for lack of traces. The delivery is `Core.receive_compose`, at the symbolic
    instance. -/
theorem honest_run_possible {A B : Agent} (hA : A ∉ bad) (hB : B ∉ bad) (n time t : Nat) :
    ∃ evs, Trace bad evs ∧ Event.delivered B A n 0 time t time ∈ evs := by
  have hw := compose_eq A B n 0 time 0 t
  have hr := Core.receive_compose (correct A B) hw (contacts := some) rfl
    (clock := window time) (window_eq_timely.mpr ⟨by omega, by omega⟩)
    (next := nextIn [.says A B (sealed B 0 (chatSig A (encodeEnv ⟨A, B, n, 0, time, t⟩))),
      .sent A B n 0 time t] B) rfl
  exact ⟨_, Run.recv (trace_send hA n time 0 t) hB (synth.inj (analz.inj (mem_insert _ _))) hr,
    List.mem_cons_self ..⟩

/-- An honest run, to look at: `#eval LeanChat.Model.honestTrace`. Alice (`user 1`) sends text 1,
    with id 1, sequence number 0 and session key 1, to Bob (`user 2`), who accepts it. -/
def honestTrace : List Event :=
  [.delivered (.user 2) (.user 1) 1 0 0 1 0,
   .says (.user 1) (.user 2) (sealed (.user 2) 1 (chatSig (.user 1) (encodeEnv ⟨.user 1, .user 2, 1, 0, 0, 1⟩))),
   .sent (.user 1) (.user 2) 1 0 0 1]

theorem honestTrace_trace : Trace {.spy} honestTrace :=
  Run.recv (trace_send (fun h => by cases h) 1 0 1 1) (fun h => by cases h)
    (synth.inj (analz.inj (mem_insert _ _)))
    (Core.receive_compose (correct _ _) (compose_eq _ _ 1 0 0 1 1) (contacts := some) rfl
      (clock := window 0) rfl rfl)

end LeanChat.Model
