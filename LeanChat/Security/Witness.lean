import LeanChat.Security.ReadCases

/-!
# The assumptions can hold (`docs/PLAN.md` §10.6, Stage 53, D35)

Red-team round 2 (S1) showed that `ReadDerivable`, the cryptographic assumption of Stages 39–52, was
false in every deployment where two honest users talk, so the theorems under `Assumptions` were
vacuous. Nothing in the project checked that the assumptions could hold. This module does, for the
assumptions as they now are, and shows that the per-run assumption excludes exactly the red team's
counterexample.

Proved:
* `assumptions_satisfiable`: under the primitive contracts, for three keys as `keygen` makes them
  (Alice's, Bob's, and Alice's next key), any message Alice's client composes to Bob, and any notice
  her key makes naming the next one, there is a deployment and a run of `Exec` in which Alice sends,
  Bob delivers, Alice rotates and Bob adopts, and every assumption of the concrete theorems holds:
  `Assumptions` (with `NoForgery`), and `wellFormedKeys`. The keys' hypotheses are those of the
  honest-run theorem `Concrete.receive_compose`, which the `protocol-honest` suite checks on real keys.
* `localStateIntegrity_initial`, `sendStateIntegrity_initial`: the client-state assumptions hold for
  a new profile; `accept_exec`, `skip_exec` and `send_exec` show each client step keeps them.
* `noForgery_excludes_forgery`: sharpness. The red team's run, Bob's client accepting a message Alice
  could compose but never sent, with nothing else in the run, is a run of `Exec`, and `NoForgery`
  fails for it.
* `verifyRotation_rotateTo`: a notice `rotateTo` makes verifies under the old key.

`trust-report` requires every assumption a theorem of `LeanChat.Security` takes to appear in the
conclusion of a registered witness (`Audit.Witnesses`), except the primitive contracts.
-/

namespace LeanChat.Security

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Trust

/-- **A notice made by `rotateTo` verifies under the old key**, naming the two keys. -/
theorem verifyRotation_rotateTo (h : Trust.Contracts.Primitives) {old : SecretKeyBlock}
    (ha : SenderOk old) {new : KeyBlock} {t : Nat} {m : SignedMessage}
    (hm : old.rotateTo new t = .ok m) :
    verifyRotation old.pub new m = .ok ⟨fingerprint old.pub, fingerprint new⟩ := by
  obtain ⟨hk, -⟩ := ha
  unfold SecretKeyBlock.rotateTo at hm
  dsimp only at hm
  unfold SecretKey.consistent at hk
  simp only [SecretKeyBlock.primary] at hk
  split at hm
  · rename_i q seed hmat hseed
    simp only [hmat, hseed, Option.any_eq_true, beq_iff_eq] at hk
    obtain ⟨pk, hpk, hq⟩ := hk
    split at hm
    · rename_i m' hsm
      cases hm
      exact verifyRotation_signRotation h seed pk hpk old.pub new (by rw [hmat, hq]) hsm
    · cases hm
  · cases hm
  · cases hm

/-- The deployment of the witness: honest Alice, with her next key, and honest Bob, each pinning the
    other out of band; nobody leaked. -/
def witnessWorld (skA skB skA' : SecretKeyBlock) : World where
  secretKey f :=
    if f = fingerprint skA.pub then some skA
    else if f = fingerprint skB.pub then some skB
    else if f = fingerprint skA'.pub then some skA'
    else none
  named f sk h := by
    split at h
    · rename_i hf; cases h; exact hf.symm
    · split at h
      · rename_i hf; cases h; exact hf.symm
      · split at h
        · rename_i hf; cases h; exact hf.symm
        · cases h
  honest f := f = fingerprint skA.pub ∨ f = fingerprint skB.pub ∨ f = fingerprint skA'.pub
  leaked _ := False
  contacts f :=
    if f = fingerprint skA.pub then [(fingerprint skB.pub, skB.pub)]
    else if f = fingerprint skB.pub then [(fingerprint skA.pub, skA.pub)]
    else []
  owner f := if f = fingerprint skB.pub then 1 else 0

/-- **The assumptions of the concrete theorems can hold, in a run with an honest delivery and an
    honest rotation** (D35). -/
theorem assumptions_satisfiable (hP : Trust.Contracts.Primitives) {skA skB skA' : SecretKeyBlock}
    {kA kB kA' : SecretKey}
    (haA : SenderOk skA) (hrA : RecipientOk skA kA) (haB : SenderOk skB) (hrB : RecipientOk skB kB)
    (haA' : SenderOk skA') (hrA' : RecipientOk skA' kA')
    (hAB : fingerprint skA.pub ≠ fingerprint skB.pub) (hA'A : fingerprint skA'.pub ≠ fingerprint skA.pub)
    (hA'B : fingerprint skA'.pub ≠ fingerprint skB.pub)
    {id body x : List UInt8} {time t : Nat} {rnd : EncryptionRandomness} {m : SignedMessage}
    (hx : compose skA skB.pub id 0 time rnd body = .ok x) (hm : skA.rotateTo skA'.pub t = .ok m) :
    ∃ (w : World) (evs : List CEvent), Exec w evs ∧ Assumptions w evs ∧
      Environment.keyBinding w evs ∧ Environment.localSecrecy w ∧ Environment.wellFormedKeys w ∧
      Environment.signatureDomain evs ∧ Environment.rngFresh evs ∧ DolevYao.NoForgery w evs ∧
      w.honest (fingerprint skA.pub) ∧ w.honest (fingerprint skB.pub) ∧
      CEvent.sent (fingerprint skA.pub) (fingerprint skB.pub) id 0 time body ∈ evs ∧
      CEvent.delivered (fingerprint skB.pub) (fingerprint skA.pub) id 0 time body time ∈ evs ∧
      CEvent.rotated (fingerprint skA.pub) (fingerprint skA'.pub) ∈ evs ∧
      CEvent.adopted (fingerprint skB.pub) (fingerprint skA.pub) (fingerprint skA'.pub) ∈ evs := by
  let w := witnessWorld skA skB skA'
  have hBA : fingerprint skB.pub ≠ fingerprint skA.pub := Ne.symm hAB
  have hskA : w.secretKey (fingerprint skA.pub) = some skA := by simp [w, witnessWorld]
  have hskB : w.secretKey (fingerprint skB.pub) = some skB := by simp [w, witnessWorld, hBA]
  have hskA' : w.secretKey (fingerprint skA'.pub) = some skA' := by
    simp [w, witnessWorld, hA'A, hA'B]
  have hA : w.honest (fingerprint skA.pub) := Or.inl rfl
  have hB : w.honest (fingerprint skB.pub) := Or.inr (Or.inl rfl)
  have kbc : ∀ b f k, (f, k) ∈ w.contacts b → ∃ sk, w.secretKey f = some sk ∧ sk.pub = k := by
    intro b f k hmem
    simp only [w, witnessWorld] at hmem
    split at hmem
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      obtain ⟨rfl, rfl⟩ := hmem
      exact ⟨skB, hskB, rfl⟩
    · split at hmem
      · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
        obtain ⟨rfl, rfl⟩ := hmem
        exact ⟨skA, hskA, rfl⟩
      · simp at hmem
  -- The run pins nothing during it, so `keyBinding` is about the initial pins.
  have kb : ∀ l : List CEvent, (∀ b f k, CEvent.pinned b f k ∉ l) → Environment.keyBinding w l :=
    fun l hl b f k hp => hp.elim (kbc b f k) (fun hm => absurd hm (hl b f k))
  have ls : Environment.localSecrecy w := fun _ _ h => h
  have hk : Environment.wellFormedKeys w := by
    intro f sk _ hsk
    simp only [w, witnessWorld] at hsk
    split at hsk
    · cases hsk; exact ⟨haA, kA, hrA⟩
    · split at hsk
      · cases hsk; exact ⟨haB, kB, hrB⟩
      · split at hsk
        · cases hsk; exact ⟨haA', kA', hrA'⟩
        · cases hsk
  -- Alice sends.
  have h1 : Exec w [.wire x, .sent (fingerprint skA.pub) (fingerprint skB.pub) id 0 time body] :=
    Exec.send Exec.nil hA hskA (by simp [w, witnessWorld, pinsOf, Contacts.lookup]) rfl hx
  -- Bob delivers what she sent.
  have hrecv : Concrete.receive skB (pinsOf w [.wire x, .sent (fingerprint skA.pub) (fingerprint skB.pub) id 0 time body]
      (fingerprint skB.pub)) time (fun _ => 0) x =
      .ok ⟨fingerprint skA.pub, fingerprint skB.pub, id, 0, time, body⟩ :=
    receive_compose hP haA hrB hx (by simp [w, witnessWorld, pinsOf, CEvent.pinStep, hBA, Contacts.lookup])
      ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ rfl
  have h2 := Exec.recv (e := ⟨fingerprint skA.pub, fingerprint skB.pub, id, 0, time, body⟩) h1 rfl hB hskB
    (fun _ => rfl) hrecv
  -- Alice rotates to her next key.
  have h3 := Exec.rotate h2 hA hskA hskA' hA'A (by simp [w, witnessWorld, hA'B, hAB]) hm
    (fun A'' h => by simp at h)
  -- Bob adopts it.
  have h4 := Exec.adopt h3 hB (by simp [w, witnessWorld, pinsOf, CEvent.pinStep, hBA, hA'B, Contacts.lookup]) hskA' hA'A
    (verifyRotation_rotateTo hP haA hm)
  refine ⟨w, _, h4, ?_⟩
  have nf : DolevYao.NoForgery w (.adopted (fingerprint skB.pub) (fingerprint skA.pub) (fingerprint skA'.pub) ::
      .wire m.serialize :: .rotated (fingerprint skA.pub) (fingerprint skA'.pub) ::
      .delivered (fingerprint skB.pub) (fingerprint skA.pub) id 0 time body time ::
      .wire x :: .sent (fingerprint skA.pub) (fingerprint skB.pub) id 0 time body :: []) := by
    refine ⟨rotationDerivable_honest (by simp), ?_, trivial⟩
    intro skB' X hsk' hX
    rw [hskB] at hsk'
    cases hsk'
    exact readDerivable_replay hP hk (kb _ (by simp)) h1 hB hskB (j := 0) rfl rfl hX
  have sd : Environment.signatureDomain (.adopted (fingerprint skB.pub) (fingerprint skA.pub) (fingerprint skA'.pub) ::
      .wire m.serialize :: .rotated (fingerprint skA.pub) (fingerprint skA'.pub) ::
      .delivered (fingerprint skB.pub) (fingerprint skA.pub) id 0 time body time ::
      .wire x :: .sent (fingerprint skA.pub) (fingerprint skB.pub) id 0 time body :: []) := by
    intro a sig h; simp at h
  have rf : Environment.rngFresh (.adopted (fingerprint skB.pub) (fingerprint skA.pub) (fingerprint skA'.pub) ::
      .wire m.serialize :: .rotated (fingerprint skA.pub) (fingerprint skA'.pub) ::
      .delivered (fingerprint skB.pub) (fingerprint skA.pub) id 0 time body time ::
      .wire x :: .sent (fingerprint skA.pub) (fingerprint skB.pub) id 0 time body :: []) := by
    show List.Nodup [(fingerprint skA.pub, id)]
    simp
  have kbE := kb (.adopted (fingerprint skB.pub) (fingerprint skA.pub) (fingerprint skA'.pub) ::
      .wire m.serialize :: .rotated (fingerprint skA.pub) (fingerprint skA'.pub) ::
      .delivered (fingerprint skB.pub) (fingerprint skA.pub) id 0 time body time ::
      .wire x :: .sent (fingerprint skA.pub) (fingerprint skB.pub) id 0 time body :: []) (by simp)
  exact ⟨⟨nf, kbE, ls, sd, rf⟩, kbE, ls, hk, sd, rf, nf, hA, hB, by simp, by simp, by simp, by simp⟩

/-- **The client-state assumptions hold for a new profile**: an empty state's counters are those of
    the empty run. (`accept_exec`, `skip_exec` and `send_exec` show each client step keeps them.) -/
theorem localStateIntegrity_initial (B : Fpr) : Environment.localStateIntegrity [] B {} :=
  fun _ => rfl

theorem sendStateIntegrity_initial (A : Fpr) : Environment.sendStateIntegrity [] A {} :=
  fun _ => rfl

/-- **`NoForgery` excludes exactly the red team's counterexample** (round 2, S1): Bob's client
    accepting a message that Alice could compose but never sent is a run of `Exec`, and `NoForgery`
    fails for it. The old assumption, quantified over every run, was therefore false; the per-run one
    says that this run is not the one that happened. -/
theorem noForgery_excludes_forgery (hP : Trust.Contracts.Primitives) {w : World} {A B : Fpr}
    {skA skB : SecretKeyBlock} {k : SecretKey} (ls : Environment.localSecrecy w)
    (hA : w.honest A) (hB : w.honest B)
    (hskA : w.secretKey A = some skA) (hskB : w.secretKey B = some skB)
    (hpin : (w.contacts B).lookup A = some skA.pub)
    (ha : SenderOk skA) (hb : RecipientOk skB k)
    {id : List UInt8} {time : Nat} {rnd : EncryptionRandomness} {body x : List UInt8}
    (hx : compose skA skB.pub id 0 time rnd body = .ok x) :
    Exec w [.delivered B A id 0 time body time, .wire x] ∧
      ¬ DolevYao.NoForgery w [.delivered B A id 0 time body time, .wire x] := by
  have hfA : fingerprint skA.pub = A := w.named A skA hskA
  have hrecv : Concrete.receive skB (pinsOf w [.wire x] B) time (fun _ => 0) x =
      .ok ⟨fingerprint skA.pub, fingerprint skB.pub, id, 0, time, body⟩ :=
    receive_compose hP ha hb hx
      (by show (w.contacts B).lookup (fingerprint skA.pub) = some skA.pub; rw [hfA]; exact hpin)
      ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩ rfl
  have hexec : Exec w [.delivered B (fingerprint skA.pub) id 0 time body time, .wire x] :=
    Exec.recv (e := ⟨fingerprint skA.pub, fingerprint skB.pub, id, 0, time, body⟩) (Exec.net Exec.nil) rfl
      hB hskB (fun _ => rfl) hrecv
  rw [hfA] at hexec
  refine ⟨hexec, fun nf => ?_⟩
  obtain ⟨key, hread⟩ := receive_readWire hrecv (readingAt w [.wire x])
  have hX := noForgery_delivered nf hskB hread
  -- The symbolic run of that step: the attacker invents its nonce, text and session key.
  have hr : Model.Trace (badAgents w) (gens (CEvent.wire x :: []).length ++ abstract [.wire x]) :=
    trace_gens Model.Run.nil (used_abstract_below [.wire x])
  have hA' : agentOf (fingerprint skA.pub) ∉ badAgents w := by rw [hfA]; exact not_badAgents ls hA
  have hp := Model.fake_parts_sign hX (fun hk => hA' ((Model.priSK_analz_spies hr).mp hk))
    (Model.parts.body (Model.parts.snd (Model.parts.inj (Model.Set.mem_insert _ _))))
  obtain ⟨-, hm⟩ := Model.chatSig_encodeEnv_parts_spies hr hA' hp
  simp [gens] at hm

end LeanChat.Security
