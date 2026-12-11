import LeanChat.Trust.Assumptions

/-!
# `DolevYaoSound`, proved (`docs/PLAN.md` §10.3, Stage 39; §10.6, Stage 53)

Stages 30–38 took `DolevYaoSound` as an assumption: every run of the concrete code has a symbolic
counterpart. This module proves that every run in which nothing was forged
(`Trust.DolevYao.NoForgery`: each message an honest client accepted in the run reads as a term the
attacker can build, and each notice it adopted is one the attacker can build) has one.
`DolevYaoSound` takes that as a hypothesis about the run, so `dolevYaoSound` needs no assumption.
(Stages 39–52 took the same property of every run, which is false: red-team round 2, S1.)

The counterpart of a run `evs` is its abstraction `abstract evs` (Stage 38), concretized by
`concretize evs`. `trace_abstract` shows it is a `Model.Trace`, by induction on `Exec`, one lemma per
step:
* `net`: the abstraction does not change;
* `send`: `Run.send` with the step's fresh values (`nonce_fresh`, `text_fresh`, `sess_fresh`), the
  number the run gives (`sentCount_abstract`), and the symbolic compose (`compose_sentTerm`);
* `recv`: three `Run.gen` steps for the step's values (`trace_gens`), then `Run.recv` on the term the
  message reads as. The symbolic receiver accepts it, with the read envelope (`receive_read`, with
  the run's counters by `nextIn_abstract`); the attacker can build it (`NoForgery`, at that step);
* `outside`: `Run.oracle` on a public datum;
* `skip`: `Run.skip`, with the run's counter.
* `rotate`: `Run.rotate`; the key names one successor in the abstraction too (`says_rotSig_abstract`).

The observations are `obs_abstract`. Neither the primitive contracts nor any assumption about keys
is needed here: honest receiving simulates whatever the bytes (`receive_read`), and an honest send's
term is the symbolic compose by construction. The contracts matter for which runs satisfy
`NoForgery`: an honest message's bytes read as the term its send put on the network (`compose_read`),
which `Security.ReadCases` turns into a proved case of the assumption.
-/

namespace LeanChat.Security

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Trust

/-- **DolevYaoSound**: every run of the concrete code in which nothing was forged (`NoForgery`), in
    a deployment where pinned keys are genuine, honest keys are not leaked and stay out of chat
    elsewhere, has a symbolic counterpart: a `Model.Trace` in which the attacker has exactly the
    leaked keys, with the same `sent`, `delivered`, `skipped`, `rotated` and `adopted` events, in the
    same order. (An assumption in Stages 30–38; proved by `dolevYaoSound`, with no assumption since
    Stage 53.) -/
def DolevYaoSound : Prop :=
  ∀ (w : World) (evs : List CEvent),
    Environment.keyBinding w evs → Environment.localSecrecy w → Environment.signatureDomain evs →
    DolevYao.NoForgery w evs → Exec w evs →
    ∃ (γ : Concretization) (sevs : List Model.Event),
      Model.Trace (γ.bad w) sevs ∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs

/-- The only part of an atom is itself. -/
theorem eq_of_mem_parts_atomic {x y : Model.Msg} (hx : x.Atomic) (hy : y ∈ Model.parts {x}) :
    y = x := by
  induction hy with
  | inj h => exact h
  | fst _ ih | snd _ ih | body _ ih | signed _ ih =>
    rw [← ih] at hx; simp [Model.Msg.Atomic] at hx

/-- Inventing a step's nonce, text and session key is a legal run, if they are fresh. -/
theorem trace_gens {bad : Model.Set Model.Agent} {sevs : List Model.Event} {L : Nat}
    (h : Model.Trace bad sevs) (hL : ∀ y ∈ Model.used sevs, msgBelow L y) :
    Model.Trace bad (gens L ++ sevs) := by
  have hn : Model.Msg.nonce L ∉ Model.used sevs := fun h => Nat.lt_irrefl _ (hL _ h)
  have ht : Model.Msg.text L ∉ Model.used (.gen (.nonce L) :: sevs) := by
    intro h
    rcases Model.Set.mem_union.mp h with h | h
    · cases eq_of_mem_parts_atomic (Model.Msg.atomic_nonce _) h
    · exact Nat.lt_irrefl _ (hL _ h)
  have hk : Model.Msg.key (.sess L) ∉ Model.used (.gen (.text L) :: .gen (.nonce L) :: sevs) := by
    intro h
    rcases Model.Set.mem_union.mp h with h | h
    · cases eq_of_mem_parts_atomic (Model.Msg.atomic_text _) h
    rcases Model.Set.mem_union.mp h with h | h
    · cases eq_of_mem_parts_atomic (Model.Msg.atomic_nonce _) h
    · exact Nat.lt_irrefl _ (hL _ h)
  exact .gen (.gen (.gen h trivial hn) trivial ht) trivial hk

theorem signatureDomain_tail {ev : CEvent} {evs : List CEvent}
    (h : Environment.signatureDomain (ev :: evs)) : Environment.signatureDomain evs :=
  fun a sig hm => h a sig (List.mem_cons_of_mem _ hm)

variable {w : World}

theorem not_badAgents (ls : Environment.localSecrecy w) {f : Fpr} (hf : w.honest f) :
    agentOf f ∉ badAgents w :=
  fun hb => ls f hf ((mem_badAgents w f).mp hb)

/-- The abstraction says a rotation notice of an honest key only for the run's `rotated` steps. -/
theorem says_rotSig_abstract {A : Fpr} {X : Model.Agent} :
    ∀ {evs : List CEvent}, Model.Event.says (agentOf A) .spy (Model.rotSig (agentOf A) X) ∈ abstract evs →
      ∃ A', CEvent.rotated A A' ∈ evs ∧ X = agentOf A'
  | [], h => by cases h
  | ev :: evs, h => by
    rw [abstract_cons] at h
    rcases List.mem_append.mp h with h | h
    · cases ev with
      | rotated a a' =>
        simp only [stepEvents, List.mem_singleton, Model.Event.says.injEq, Model.rotSig,
          Model.Msg.sign.injEq, Model.Msg.mpair.injEq, Model.Msg.agent.injEq, true_and] at h
        obtain ⟨ha, -, -, rfl⟩ := h
        have : A = a := by rw [← fprOf_agentOf A, ← fprOf_agentOf a, ha]
        subst this
        exact ⟨a', List.mem_cons_self .., rfl⟩
      | outside => simp [stepEvents, oracleSig, Model.rotSig] at h
      | sent => simp [stepEvents, agentOf] at h
      | delivered => simp [stepEvents, gens] at h
      | _ => simp [stepEvents] at h
    · obtain ⟨A', hr, hx⟩ := says_rotSig_abstract h
      exact ⟨A', List.mem_cons_of_mem _ hr, hx⟩

/-- `NoForgery` of a run holds of the run before its last event. -/
theorem noForgery_tail {ev : CEvent} {evs : List CEvent} (h : DolevYao.NoForgery w (ev :: evs)) :
    DolevYao.NoForgery w evs := by
  cases ev with
  | delivered =>
    cases evs with
    | nil => trivial
    | cons ev' evs' => cases ev' <;> first | exact h.2 | exact h
  | adopted => exact h.2
  | _ => exact h

/-- `NoForgery` at a delivery: the bytes accepted, read at that step, are the attacker's. -/
theorem noForgery_delivered {b a : Fpr} {id : List UInt8} {q time now : Nat} {body x : List UInt8}
    {evs : List CEvent} (h : DolevYao.NoForgery w (.delivered b a id q time body now :: .wire x :: evs))
    {skB : SecretKeyBlock} {X : Model.Msg} (hsk : w.secretKey b = some skB)
    (hX : readWire (readingAt w (.wire x :: evs)) skB x = .ok X) :
    X ∈ Model.synth (Model.analz (Model.spies (badAgents w)
      (gens (CEvent.wire x :: evs).length ++ abstract (.wire x :: evs)))) :=
  h.1 skB X hsk hX

/-- **The abstraction of a run is a trace**, in a run where nothing was forged (`NoForgery`). -/
theorem trace_abstract (ls : Environment.localSecrecy w) {evs : List CEvent} (h : Exec w evs)
    (sd : Environment.signatureDomain evs) (nf : DolevYao.NoForgery w evs) :
    Model.Trace (badAgents w) (abstract evs) := by
  induction h with
  | nil => exact .nil
  | net _ ih => exact ih (signatureDomain_tail sd) (noForgery_tail nf)
  | @send evs A B skA pkB id seq time rnd body x _ hA _ _ hseq _ ih =>
    rw [abstract_send]
    exact .send (ih (signatureDomain_tail (signatureDomain_tail sd)) (noForgery_tail (noForgery_tail nf)))
      (not_badAgents ls hA) (nonce_fresh evs) (sess_fresh evs) (text_fresh evs)
      (by rw [sentCount_abstract]; exact hseq) (compose_sentTerm ..)
  | @recv evs B skB next x e now hx hw hB hsk hnext hrecv ih =>
    have sd' := signatureDomain_tail sd
    have nf' := noForgery_tail nf
    have hfpr : fingerprint skB.pub = B := w.named B skB hsk
    rw [abstract_delivered w ((receive_toFpr hrecv).trans hfpr) now evs]
    obtain ⟨X, hX, hacc⟩ := receive_read hrecv (readingAt w evs)
      (contacts := fun a => if ((pinsOf w evs B).lookup (fprOf a)).isSome then some a else none)
      (fun f hf => by simp [hf])
      (next' := Model.nextIn (gens evs.length ++ abstract evs) (agentOf B))
      (fun f => by rw [nextIn_gens, nextIn_abstract, hnext])
    rw [hfpr] at hacc
    have hder : X ∈ Model.synth (Model.analz (Model.spies (badAgents w) (gens evs.length ++ abstract evs))) := by
      cases evs with
      | nil => cases hw
      | cons ev evs' =>
        simp only [List.head?_cons, Option.some.injEq] at hw
        subst hw
        exact noForgery_delivered nf hsk hX
    exact .recv (trace_gens (ih sd' nf') (used_abstract_below evs)) (not_badAgents ls hB) hder hacc
  | outside _ hA _ _ _ ih =>
    rw [abstract_outside]
    exact .oracle (ih (signatureDomain_tail sd) (noForgery_tail nf)) (not_badAgents ls hA)
      (Model.synth.number 0)
  | skip _ hB hlt ih =>
    rw [abstract_skipped]
    exact .skip (ih (signatureDomain_tail sd) (noForgery_tail nf)) (not_badAgents ls hB)
      (by rw [nextIn_abstract]; exact hlt)
  | rotate _ hA _ _ _ _ _ hone ih =>
    rw [abstract_rotate]
    exact .rotate (ih (signatureDomain_tail (signatureDomain_tail sd)) (noForgery_tail (noForgery_tail nf)))
      (not_badAgents ls hA) fun X hX => by
        obtain ⟨A'', hr, rfl⟩ := says_rotSig_abstract hX
        rw [hone A'' hr]
  | adopt _ hB _ _ _ _ ih =>
    rw [abstract_adopted]
    exact .adopt (ih (signatureDomain_tail sd) (noForgery_tail nf)) (not_badAgents ls hB) nf.1
  | unpin _ _ ih =>
    rw [abstract_unpinned]
    exact ih (signatureDomain_tail sd) (noForgery_tail nf)
  | pin _ _ ih =>
    rw [abstract_pinned]
    exact ih (signatureDomain_tail sd) (noForgery_tail nf)

/-- **The symbolic counterpart of a run** in which nothing was forged: its abstraction, concretized
    by `concretize`. -/
theorem counterpart (ls : Environment.localSecrecy w) {evs : List CEvent}
    (sd : Environment.signatureDomain evs) (nf : DolevYao.NoForgery w evs) (h : Exec w evs) :
    ∃ (γ : Concretization) (sevs : List Model.Event),
      Model.Trace (γ.bad w) sevs ∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs :=
  ⟨concretize evs, abstract evs, trace_abstract ls h sd nf, obs_abstract evs⟩

/-- **`DolevYaoSound` holds**, with no assumption: every run in which nothing was forged has a
    symbolic counterpart. -/
theorem dolevYaoSound : DolevYaoSound :=
  fun _ _ _ ls sd nf h => counterpart ls sd nf h

/-- The counterpart of a run under the assumptions of the concrete theorems. -/
theorem _root_.LeanChat.Trust.Assumptions.counterpart {evs : List CEvent} (asm : Assumptions w evs)
    (h : Exec w evs) :
    ∃ (γ : Concretization) (sevs : List Model.Event),
      Model.Trace (γ.bad w) sevs ∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs :=
  Security.counterpart asm.localSecrecy asm.signatureDomain asm.noForgery h

end LeanChat.Security
