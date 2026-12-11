import LeanChat.Security.Reading

/-!
# The abstraction of a run (`docs/PLAN.md` §10.3, Stage 38)

Stage 37 read one message as a term. This module turns a whole run of the concrete code
(`Exec`) into a list of symbolic events, `abstract evs`, and proves the bookkeeping that Stage 39's
induction needs, so that each step of that induction is one lemma.

**Indices by position** (D15). The step whose event sits at position `L` of a run (the number of
events before it) owns nonce `L`, text `L` and session key `L`. Positions only grow, so a step's
indices are fresh in everything before it: that is `used_abstract_below`.

**The abstraction, by step** (newest first, as runs are):

| Concrete event | Symbolic events |
|---|---|
| `sent a b id q time body` at `L` | `says A B X`, `sent A B L q time L`, with `X` the symbolic compose at `L` (`sentTerm`) |
| `delivered b a id q time body now` at `L` | `delivered B A j q time j now` after `gen` of session key, text and nonce `L` (`gens`) |
| `skipped b a j` | `skipped B A j` |
| `outside a sig` | `says A spy (sign A ⦃tag (other 0), number 0⦄)`, an `oracle` signature (D17) |
| `wire x` | nothing: what the attacker sends is accounted for where a client accepts it |

with `A = agentOf a`, `B = agentOf b`, and `j` the position of the honest `sent` event with the
same envelope if there is one, `L` if there is none (`envIndex`). So a message an honest user
composed is delivered with that send's indices, and anything else with fresh ones the attacker
invented: the attacker's "hello" is its own text, not an honest one.

`readingAt w evs` is the `Reading` (Stage 37) of the step at position `evs.length`: envelopes read
with `envIndex`, and a session key with the position of the honest send that composed the envelope,
if reading that send's bytes with its recipient's key gives the same session key (`sendKeyAt`), or
`evs.length`.

`concretize evs` maps the indices back: agents to fingerprints (`fprOf`), and nonce and text `i` to
the id and body of the event at position `i`. Several indices may map to the same bytes.

Proved, with no assumption:
* `obs_abstract`: the `sent`, `delivered` and `skipped` events of the abstraction, concretized, are
  those of the run, in order.
* `used_abstract_below`: every index used in the abstraction is below the run's length, so the
  values of the next step are fresh (`nonce_fresh`, `text_fresh`, `sess_fresh`).
* `nextIn_abstract`, `sentCount_abstract`: the numbers a receiver expects and a sender uses are the
  run's, through `agentOf`.
* `abstract_delivered`: a delivery's events are those `Run.recv` adds for the message read with
  `readingAt`, after the step's `gens`.
-/

namespace LeanChat.Security

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-! ## Indices below a bound -/

/-- Every session-key index in `k` is below `L`. -/
def keyBelow (L : Nat) : Model.Key → Prop
  | .sess k => k < L
  | _ => True

/-- Every nonce, text and session-key index in `x` is below `L`. -/
def msgBelow (L : Nat) : Model.Msg → Prop
  | .nonce n => n < L
  | .text n => n < L
  | .key k => keyBelow L k
  | .mpair x y => msgBelow L x ∧ msgBelow L y
  | .crypt k x => keyBelow L k ∧ msgBelow L x
  | .sign _ x => msgBelow L x
  | _ => True

theorem keyBelow_mono {L L' : Nat} (h : L ≤ L') {k : Model.Key} (hk : keyBelow L k) :
    keyBelow L' k := by
  cases k <;> simp only [keyBelow] at hk ⊢ <;> omega

theorem msgBelow_mono {L L' : Nat} (h : L ≤ L') {x : Model.Msg} (hx : msgBelow L x) :
    msgBelow L' x := by
  induction x with
  | nonce | text => simp only [msgBelow] at hx ⊢; omega
  | key k => exact keyBelow_mono h hx
  | mpair _ _ ih₁ ih₂ => exact ⟨ih₁ hx.1, ih₂ hx.2⟩
  | crypt k _ ih => exact ⟨keyBelow_mono h hx.1, ih hx.2⟩
  | sign _ _ ih => exact ih hx
  | agent | number | tag => trivial

/-- The parts of terms whose indices are below `L` have their indices below `L`. -/
theorem msgBelow_parts {L : Nat} {H : Model.Set Model.Msg} (hH : ∀ x ∈ H, msgBelow L x) :
    ∀ y ∈ Model.parts H, msgBelow L y := by
  intro y hy
  induction hy with
  | inj h => exact hH _ h
  | fst _ ih => exact ih.1
  | snd _ ih => exact ih.2
  | body _ ih => exact ih.2
  | signed _ ih => exact ih

theorem msgBelow_parts_singleton {L : Nat} {x : Model.Msg} (hx : msgBelow L x) :
    ∀ y ∈ Model.parts {x}, msgBelow L y :=
  msgBelow_parts fun _ h => by rw [Model.Set.mem_singleton_iff.mp h]; exact hx

/-! ## Positions in a run -/

/-- The position of the newest occurrence of `ev` in `evs`: the number of events before it. -/
def posOf (ev : CEvent) : List CEvent → Option Nat
  | [] => none
  | e :: evs => if e = ev then some evs.length else posOf ev evs

theorem posOf_spec {ev : CEvent} :
    ∀ {evs : List CEvent} {j : Nat}, posOf ev evs = some j → j < evs.length ∧ evs.reverse[j]? = some ev
  | [], _, h => by cases h
  | e :: evs, j, h => by
    unfold posOf at h
    split at h
    · rename_i he
      cases h
      subst he
      simp
    · obtain ⟨hj, hr⟩ := posOf_spec h
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      rw [List.reverse_cons, List.getElem?_append_left (by simpa using hj)]
      exact hr

/-- The id and body of a `sent` or `delivered` event. -/
def CEvent.idBody : CEvent → List UInt8 × List UInt8
  | .sent _ _ id _ _ body => (id, body)
  | .delivered _ _ id _ _ body _ => (id, body)
  | _ => ([], [])

/-- The id and body of the event at position `i` of a run. -/
def idBodyAt (evs : List CEvent) (i : Nat) : List UInt8 × List UInt8 :=
  (evs.reverse[i]?.map CEvent.idBody).getD ([], [])

theorem idBodyAt_cons_of_lt {ev : CEvent} {evs : List CEvent} {i : Nat} (h : i < evs.length) :
    idBodyAt (ev :: evs) i = idBodyAt evs i := by
  unfold idBodyAt
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using h)]

@[simp] theorem idBodyAt_cons_length (ev : CEvent) (evs : List CEvent) :
    idBodyAt (ev :: evs) evs.length = ev.idBody := by
  simp [idBodyAt]

theorem idBodyAt_of_posOf {ev : CEvent} {evs : List CEvent} {j : Nat} (h : posOf ev evs = some j) :
    idBodyAt evs j = ev.idBody := by
  simp [idBodyAt, (posOf_spec h).2]

/-! ## The abstraction -/

/-- The signature an `outside` step stands for (D17): `a`'s signature, outside chat, on a public
    datum. -/
def oracleSig (a : Model.Agent) : Model.Msg := .sign a ⦃.tag (.other 0), .number 0⦄

/-- What honest `a` sends `b` at position `L`, numbered `q`, at `time`: `Core.compose Symbolic` with
    nonce, session key and text `L`. -/
def sentTerm (a b : Model.Agent) (L q time : Nat) : Model.Msg :=
  Model.Sym.sealed b L (Model.Sym.chatSig a (Model.Sym.encodeEnv ⟨a, b, L, q, time, L⟩))

theorem compose_sentTerm (a b : Model.Agent) (L q time : Nat) :
    Core.compose Model.Symbolic a b L q time L L = .ok (sentTerm a b L q time) :=
  Model.Sym.compose_eq a b L q time L L

/-- The values the attacker invents at position `L`, newest first: nonce, text, then session key. -/
def gens (L : Nat) : List Model.Event :=
  [.gen (.key (.sess L)), .gen (.text L), .gen (.nonce L)]

/-- The index of the envelope `⟨a, b, id, q, time, body⟩` read at position `evs.length`: the
    position of the honest send that composed it, or `evs.length`. -/
def envIndex (evs : List CEvent) (a b : Fpr) (id : List UInt8) (q time : Nat) (body : List UInt8) :
    Nat :=
  (posOf (.sent a b id q time body) evs).getD evs.length

theorem envIndex_le (evs : List CEvent) (a b : Fpr) (id : List UInt8) (q time : Nat)
    (body : List UInt8) : envIndex evs a b id q time body ≤ evs.length := by
  unfold envIndex
  cases h : posOf (.sent a b id q time body) evs with
  | none => simp
  | some j => simp only [Option.getD_some]; exact Nat.le_of_lt (posOf_spec h).1

/-- The symbolic events of the step `ev` taken after `evs` (so at position `evs.length`), newest
    first. -/
def stepEvents (evs : List CEvent) : CEvent → List Model.Event
  | .wire _ => []
  | .outside a _ => [.says (agentOf a) .spy (oracleSig (agentOf a))]
  | .sent a b _ q time _ =>
    [.says (agentOf a) (agentOf b) (sentTerm (agentOf a) (agentOf b) evs.length q time),
     .sent (agentOf a) (agentOf b) evs.length q time evs.length]
  | .delivered b a id q time body now =>
    .delivered (agentOf b) (agentOf a) (envIndex evs a b id q time body) q time
      (envIndex evs a b id q time body) now :: gens evs.length
  | .skipped b a j => [.skipped (agentOf b) (agentOf a) j]
  | .rotated a a' => [.says (agentOf a) .spy (Model.rotSig (agentOf a) (agentOf a'))]
  | .adopted b a a' => [.adopted (agentOf b) (agentOf a) (agentOf a')]
  | .unpinned _ _ => []
  | .pinned _ _ _ => []

/-- **The abstraction of a run**: its steps' symbolic events, newest first. -/
def abstract : List CEvent → List Model.Event
  | [] => []
  | ev :: evs => stepEvents evs ev ++ abstract evs

@[simp] theorem abstract_nil : abstract [] = [] := rfl

theorem abstract_cons (ev : CEvent) (evs : List CEvent) :
    abstract (ev :: evs) = stepEvents evs ev ++ abstract evs := rfl

@[simp] theorem abstract_wire (x : List UInt8) (evs : List CEvent) :
    abstract (.wire x :: evs) = abstract evs := rfl

/-- An honest send's events: what `Run.send` adds, at the step's indices. -/
theorem abstract_send (x : List UInt8) (a b : Fpr) (id : List UInt8) (q time : Nat)
    (body : List UInt8) (evs : List CEvent) :
    abstract (.wire x :: .sent a b id q time body :: evs) =
      .says (agentOf a) (agentOf b) (sentTerm (agentOf a) (agentOf b) evs.length q time) ::
        .sent (agentOf a) (agentOf b) evs.length q time evs.length :: abstract evs := rfl

theorem abstract_outside (a : Fpr) (sig : Signature) (evs : List CEvent) :
    abstract (.outside a sig :: evs) = .says (agentOf a) .spy (oracleSig (agentOf a)) :: abstract evs :=
  rfl

theorem abstract_skipped (b a : Fpr) (j : Nat) (evs : List CEvent) :
    abstract (.skipped b a j :: evs) = .skipped (agentOf b) (agentOf a) j :: abstract evs := rfl

/-- An honest rotation's events: what `Run.rotate` adds (Stage 44). -/
theorem abstract_rotate (x : List UInt8) (a a' : Fpr) (evs : List CEvent) :
    abstract (.wire x :: .rotated a a' :: evs) =
      .says (agentOf a) .spy (Model.rotSig (agentOf a) (agentOf a')) :: abstract evs := rfl

theorem abstract_adopted (b a a' : Fpr) (evs : List CEvent) :
    abstract (.adopted b a a' :: evs) = .adopted (agentOf b) (agentOf a) (agentOf a') :: abstract evs :=
  rfl

@[simp] theorem abstract_unpinned (b a : Fpr) (evs : List CEvent) :
    abstract (.unpinned b a :: evs) = abstract evs := rfl

@[simp] theorem abstract_pinned (b f : Fpr) (k : OpenPGP.KeyBlock) (evs : List CEvent) :
    abstract (.pinned b f k :: evs) = abstract evs := rfl

/-! ## Reading at a step -/

/-- The session key of `x`, read with the key of recipient `b`, if it decrypts. -/
def sessionKeyOf (w : World) (b : Fpr) (x : List UInt8) : Option (List UInt8) :=
  (w.secretKey b).bind fun sk => (unsealParts sk x).toOption.map Prod.fst

/-- The session key of the send at position `j`, read from its bytes (the `wire` event at position
    `j + 1`, just after the `sent` event) with the key of recipient `b`. -/
def sendKeyAt (w : World) (evs : List CEvent) (b : Fpr) (j : Nat) : Option (List UInt8) :=
  match evs.reverse[j + 1]? with
  | some (.wire x) => sessionKeyOf w b x
  | _ => none

/-- **The reading at a step**: of the step at position `evs.length`. An envelope reads with
    `envIndex`. A session key reads with the position of the honest send that composed the envelope
    it opened, if it is that send's session key (`sendKeyAt`); what no honest step made reads with
    `evs.length`. -/
def readingAt (w : World) (evs : List CEvent) : Reading where
  nonce e := envIndex evs e.fromFpr e.toFpr e.msgId e.seq e.timestamp e.body
  text e := envIndex evs e.fromFpr e.toFpr e.msgId e.seq e.timestamp e.body
  sess key e :=
    match posOf (.sent e.fromFpr e.toFpr e.msgId e.seq e.timestamp e.body) evs with
    | some j => if sendKeyAt w evs e.toFpr j = some key then j else evs.length
    | none => evs.length

/-- A delivery's events: the `gens` of its step, then the `delivered` event `Run.recv` adds for
    envelope `e` read with `readingAt`. -/
theorem abstract_delivered (w : World) {b : Fpr} {e : ByteEnvelope} (hb : e.toFpr = b) (now : Nat)
    (evs : List CEvent) :
    abstract (.delivered b e.fromFpr e.msgId e.seq e.timestamp e.body now :: evs) =
      .delivered (agentOf b) ((readingAt w evs).env e).fromFpr ((readingAt w evs).env e).msgId
        ((readingAt w evs).env e).seq ((readingAt w evs).env e).timestamp
        ((readingAt w evs).env e).body now :: (gens evs.length ++ abstract evs) := by
  subst hb; rfl

/-! ## Freshness -/

/-- **Every index used in the abstraction of a run is below the run's length.** -/
theorem used_abstract_below : ∀ (evs : List CEvent), ∀ y ∈ Model.used (abstract evs),
    msgBelow evs.length y
  | [], y, ⟨k, hy, hk⟩ => by
    subst hy
    cases k <;> first | trivial | exact absurd hk id
  | ev :: evs, y, hy => by
    have ih := used_abstract_below evs
    have mono : ∀ y ∈ Model.used (abstract evs), msgBelow (ev :: evs).length y :=
      fun y h => msgBelow_mono (by simp) (ih y h)
    have hL : ∀ {n}, n ≤ evs.length → n < (ev :: evs).length := by
      intro n h; simp only [List.length_cons]; omega
    cases ev with
    | wire => exact mono y hy
    | skipped | unpinned | pinned => exact mono y hy
    | adopted => exact mono y hy
    | rotated a a' =>
      rcases hy with hy | hy
      · refine msgBelow_parts_singleton ?_ y hy
        simp [Model.rotSig, msgBelow]
      · exact mono y hy
    | outside a sig =>
      rcases hy with hy | hy
      · exact msgBelow_parts_singleton (L := (CEvent.outside a sig :: evs).length)
          (x := oracleSig (agentOf a)) ⟨trivial, trivial⟩ y hy
      · exact mono y hy
    | sent a b id q time body =>
      rcases hy with hy | rfl | rfl | hy
      · refine msgBelow_parts_singleton ?_ y hy
        simp [sentTerm, Model.Sym.sealed, Model.Sym.chatSig, Model.Sym.encodeEnv, msgBelow, keyBelow]
      · exact hL (Nat.le_refl _)
      · exact hL (Nat.le_refl _)
      · exact mono y hy
    | delivered b a id q time body now =>
      have hj := envIndex_le evs a b id q time body
      rcases hy with rfl | rfl | hy | hy | hy | hy
      · exact hL hj
      · exact hL hj
      · exact msgBelow_parts_singleton (x := .key (.sess evs.length)) (hL (Nat.le_refl _)) y hy
      · exact msgBelow_parts_singleton (x := .text evs.length) (hL (Nat.le_refl _)) y hy
      · exact msgBelow_parts_singleton (x := .nonce evs.length) (hL (Nat.le_refl _)) y hy
      · exact mono y hy

theorem not_used_abstract {evs : List CEvent} {x : Model.Msg} (hx : ¬ msgBelow evs.length x) :
    x ∉ Model.used (abstract evs) :=
  fun h => hx (used_abstract_below evs x h)

/-- The nonce of the next step is fresh. -/
theorem nonce_fresh (evs : List CEvent) : Model.Msg.nonce evs.length ∉ Model.used (abstract evs) :=
  not_used_abstract (Nat.lt_irrefl _)

/-- The text of the next step is fresh. -/
theorem text_fresh (evs : List CEvent) : Model.Msg.text evs.length ∉ Model.used (abstract evs) :=
  not_used_abstract (Nat.lt_irrefl _)

/-- The session key of the next step is fresh. -/
theorem sess_fresh (evs : List CEvent) :
    Model.Msg.key (.sess evs.length) ∉ Model.used (abstract evs) :=
  not_used_abstract (Nat.lt_irrefl _)

/-! ## Counters -/

@[simp] theorem nextIn_gens (L : Nat) (sevs : List Model.Event) (b a : Model.Agent) :
    Model.nextIn (gens L ++ sevs) b a = Model.nextIn sevs b a := rfl

/-- **The number a receiver expects is the run's.** -/
theorem nextIn_abstract (b a : Fpr) :
    ∀ evs : List CEvent, Model.nextIn (abstract evs) (agentOf b) (agentOf a) = nextOf evs b a
  | [] => rfl
  | ev :: evs => by
    have ih := nextIn_abstract b a evs
    cases ev <;>
      simp [abstract_cons, stepEvents, gens, Model.nextIn, Model.nextStep, nextOf, CEvent.nextStep,
        ih]

/-- **The number a sender uses is the run's.** -/
theorem sentCount_abstract (a b : Fpr) :
    ∀ evs : List CEvent, (Model.sentSeq (abstract evs) (agentOf a) (agentOf b)).length = sentCount evs a b
  | [] => rfl
  | ev :: evs => by
    have ih := sentCount_abstract a b evs
    simp only [Model.sentSeq, sentCount, Security.sentSeq, List.filterMap_reverse, List.length_reverse]
      at ih ⊢
    cases ev with
    | sent a' b' =>
      by_cases hab : a' = a ∧ b' = b <;>
        simp [abstract_cons, stepEvents, List.filterMap_cons, Model.sentBy, CEvent.sentBy, hab, ih]
    | _ => simp [abstract_cons, stepEvents, gens, List.filterMap_cons, Model.sentBy, CEvent.sentBy, ih]

/-! ## Observations -/

/-- **The concretization of a run**: agents as fingerprints, and nonce and text `i` as the id and
    body of the event at position `i`. -/
def concretize (evs : List CEvent) : Concretization :=
  ⟨fprOf, fun i => (idBodyAt evs i).1, fun i => (idBodyAt evs i).2⟩

@[simp] theorem concretize_agent (evs : List CEvent) (f : Fpr) :
    (concretize evs).agent (agentOf f) = f := fprOf_agentOf f

/-- The symbolic agents whose keys the attacker has: those standing for leaked fingerprints. -/
def badAgents (w : World) : Model.Set Model.Agent := fun a => w.leaked (fprOf a)

@[simp] theorem mem_badAgents (w : World) (f : Fpr) : agentOf f ∈ badAgents w ↔ w.leaked f := by
  show w.leaked (fprOf (agentOf f)) ↔ w.leaked f
  rw [fprOf_agentOf]

/-- The concretization's compromised agents are `badAgents`, whatever the run. -/
theorem concretize_bad (w : World) (evs : List CEvent) : (concretize evs).bad w = badAgents w := rfl

/-- What is said to a user is never observed: only rotation notices, said to `spy`, are. -/
@[simp] theorem obs_says_agentOf (γ : Concretization) (a : Model.Agent) (b : Fpr) (x : Model.Msg) :
    γ.obs (.says a (agentOf b) x) = none := rfl

@[simp] theorem obs_sent (γ : Concretization) (a b : Model.Agent) (n q time t : Nat) :
    γ.obs (.sent a b n q time t) = some (.sent (γ.agent a) (γ.agent b) (γ.nonce n) q time (γ.text t)) :=
  rfl

/-- The observations of the abstraction, under any concretization that maps agents back and the
    indices of the run's positions to their ids and bodies, are those of the run. -/
theorem obs_abstract_of {γ : Concretization} (hγ : ∀ f, γ.agent (agentOf f) = f) :
    ∀ evs : List CEvent, (∀ i < evs.length, (γ.nonce i, γ.text i) = idBodyAt evs i) →
      evs.filterMap CEvent.obs = (abstract evs).filterMap γ.obs
  | [], _ => rfl
  | ev :: evs, h => by
    have ih := obs_abstract_of hγ evs fun i hi => by
      rw [h i (by simp only [List.length_cons]; omega), idBodyAt_cons_of_lt hi]
    have hL := h evs.length (by simp)
    rw [idBodyAt_cons_length] at hL
    rw [abstract_cons, List.filterMap_append, List.filterMap_cons, ← ih]
    cases ev with
    | wire => simp [stepEvents, CEvent.obs]
    | outside => simp [stepEvents, List.filterMap_cons, CEvent.obs, Concretization.obs, oracleSig]
    | skipped => simp [stepEvents, CEvent.obs, Concretization.obs, hγ]
    | unpinned => simp [stepEvents, CEvent.obs]
    | pinned => simp [stepEvents, CEvent.obs]
    | adopted => simp [stepEvents, CEvent.obs, Concretization.obs, hγ]
    | rotated => simp [stepEvents, CEvent.obs, Concretization.obs, Model.rotSig, hγ]
    | sent a b id q time body =>
      simp only [CEvent.idBody, Prod.mk.injEq] at hL
      simp [stepEvents, List.filterMap_cons, CEvent.obs, hγ, hL.1, hL.2]
    | delivered b a id q time body now =>
      have hj : (γ.nonce (envIndex evs a b id q time body), γ.text (envIndex evs a b id q time body)) =
          (id, body) := by
        unfold envIndex
        cases hp : posOf (.sent a b id q time body) evs with
        | none => simpa [CEvent.idBody] using hL
        | some j =>
          have hj := (posOf_spec hp).1
          rw [Option.getD_some, h j (by simp only [List.length_cons]; omega),
            idBodyAt_cons_of_lt hj, idBodyAt_of_posOf hp]
          rfl
      simp only [Prod.mk.injEq] at hj
      simp [stepEvents, gens, List.filterMap_cons, CEvent.obs, Concretization.obs, hγ, hj.1, hj.2]

/-- **The abstraction observes what the run does**: its `sent`, `delivered` and `skipped` events,
    concretized by `concretize evs`, are the run's, in order. -/
theorem obs_abstract (evs : List CEvent) :
    evs.filterMap CEvent.obs = (abstract evs).filterMap (concretize evs).obs :=
  obs_abstract_of (concretize_agent evs) evs fun _ _ => rfl

end LeanChat.Security
