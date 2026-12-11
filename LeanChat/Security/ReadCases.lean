import LeanChat.Security

/-!
# What `NoForgery` still says (`docs/PLAN.md` §10.3, Stage 40; §10.6, Stage 53)

`Trust.DolevYao.NoForgery` is the one cryptographic assumption (Stage 53; Stages 39–52 stated it, as
`ReadDerivable` and `RotationDerivable`, of every run, which was false): in a run, each message an
honest client accepted reads as a term the attacker can build, and each notice it adopted is one the
attacker can build. This module proves the cases of it that need no cryptography, at each step, and
names what is left.

Proved:
* `readDerivable_leaked`, with no assumption beyond `localSecrecy`: if the sender an accepted
  envelope names is leaked, the term it reads as is one the attacker builds. No honest user
  composed that envelope (only honest users send, and they are not leaked), so it reads with the
  fresh indices of its step, which the attacker has just invented, and the attacker holds the
  sender's signing key and every public key.
* `readDerivable_replay`, under the primitive contracts and `wellFormedKeys`: the bytes of an
  honest send to `B`, read by `B` at any later step, read as exactly the term that send put on the
  network (`compose_read`), which the attacker has seen. This uses that each `sent` event occurs
  once in a run (`Exec.count_sent_le_one`, from the numbering), so the reading finds that send, and
  that the reading gives a session key its send's index together with its send's envelope.
* `rotationDerivable_leaked`, `rotationDerivable_honest`: a notice from a leaked key, or one an
  honest key made, is one the attacker can build.
* `noForgery_of_rest`: these cases and `NoForgeryRest` of a run give `NoForgery` of it.

`NoForgeryRest` is what remains, at each step of the run: an accepted message whose sender is not
leaked and whose bytes are not those of an honest send to the receiver reads as a term the attacker
can build; a notice adopted from an unleaked key, naming a successor that key never named, is one
the attacker can build. In a run where neither kind of step happens, it holds trivially. In a
deployment where every user is honest or leaked, the sender is honest, and the claim is:
* if the honest sender never composed the envelope, the message cannot be accepted at all (no term
  with a chat signature by an honest agent on a new envelope is derivable): **unforgeability** of
  Ed25519, with the chat tag keeping signatures made elsewhere apart;
* if it did, the bytes are another encryption of it (another session key, or the same one in other
  bytes) to the receiver, and reading them gives a term the attacker can build only if it learned the
  plaintext or the session key: **IND-CCA** of ECDH with AES key wrap and SEIPDv1 with its MDC.

A user who is neither honest nor leaked is, for the model, one who never signs chat messages; such
users should be counted as leaked when the theorems are applied.
-/

namespace LeanChat.Security

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Trust

/-! ## Positions in a run -/

theorem getElem?_reverse_cons {ev : CEvent} {evs : List CEvent} {i : Nat} {e : CEvent}
    (h : (ev :: evs).reverse[i]? = some e) :
    (i < evs.length ∧ evs.reverse[i]? = some e) ∨ (i = evs.length ∧ e = ev) := by
  rw [List.reverse_cons] at h
  by_cases hi : i < evs.length
  · rw [List.getElem?_append_left (by simpa using hi)] at h
    exact .inl ⟨hi, h⟩
  · rw [List.getElem?_append_right (by simp; omega)] at h
    have h0 : i - evs.reverse.length = 0 := by
      rcases hk : i - evs.reverse.length with _ | k
      · rfl
      · rw [hk] at h; simp at h
    rw [h0] at h
    simp at h
    simp only [List.length_reverse] at h0
    exact .inr ⟨by omega, h.symm⟩

theorem lt_of_getElem?_reverse {evs : List CEvent} {i : Nat} {e : CEvent}
    (h : evs.reverse[i]? = some e) : i < evs.length := by
  obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h
  simpa using hi

theorem mem_of_getElem?_reverse {evs : List CEvent} {i : Nat} {e : CEvent}
    (h : evs.reverse[i]? = some e) : e ∈ evs :=
  List.mem_reverse.mp (List.mem_of_getElem? h)

theorem getElem?_reverse_cons_of {ev : CEvent} {evs : List CEvent} {i : Nat} {e : CEvent}
    (h : evs.reverse[i]? = some e) : (ev :: evs).reverse[i]? = some e := by
  rw [List.reverse_cons, List.getElem?_append_left (by simpa using lt_of_getElem?_reverse h)]
  exact h

/-- The position of an event that occurs once is found by `posOf`. -/
theorem posOf_of_count {ev : CEvent} :
    ∀ {evs : List CEvent} {j : Nat}, evs.count ev ≤ 1 → evs.reverse[j]? = some ev →
      posOf ev evs = some j
  | [], _, _, hj => by simp at hj
  | e :: evs, j, hc, hj => by
    unfold posOf
    rcases getElem?_reverse_cons hj with ⟨_, hj'⟩ | ⟨rfl, rfl⟩
    · have hne : e ≠ ev := by
        rintro rfl
        have h0 : evs.count e = 0 := by
          have := hc
          rw [List.count_cons] at this
          simp only [BEq.rfl, ↓reduceIte] at this
          omega
        exact (List.count_eq_zero.mp h0) (mem_of_getElem?_reverse hj')
      simp only [hne, ↓reduceIte]
      exact posOf_of_count (Nat.le_trans (List.count_le_count_cons ..) hc) hj'
    · simp

theorem mem_of_lookup {l : Contacts} {a : Fpr} {b : KeyBlock} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  unfold Contacts.lookup at h
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h
  have hm := List.mem_of_find?_eq_some hp
  have ha : p.1 = a := beq_iff_eq.mp (List.find?_some (p := fun x : List UInt8 × KeyBlock => x.fst == a) hp)
  rw [← ha]
  exact hm

/-! ## Sends in a run -/

variable {w : World}

/-- A message's number is below the count of what its sender sent that recipient so far. -/
theorem Exec.sent_seq_lt {evs : List CEvent} (h : Exec w evs) {A B : Fpr} {n : List UInt8}
    {q time : Nat} {t : List UInt8} (hs : CEvent.sent A B n q time t ∈ evs) :
    q < sentCount evs A B := by
  have hm : (n, q, time, t) ∈ sentSeq evs A B := mem_sentSeq.mpr ⟨n, q, time, t, rfl, hs⟩
  have hq : q ∈ (sentSeq evs A B).map (·.2.1) := List.mem_map.mpr ⟨_, hm, rfl⟩
  rw [Exec.sent_numbered h A B, List.mem_range] at hq
  exact hq

/-- **Each `sent` event occurs once in a run**: a sender numbers its messages to each recipient
    0, 1, 2, …. -/
theorem Exec.count_sent_le_one {evs : List CEvent} (h : Exec w evs) (A B : Fpr) (n : List UInt8)
    (q time : Nat) (t : List UInt8) : evs.count (.sent A B n q time t) ≤ 1 := by
  induction h with
  | nil => simp
  | @send evs A' B' skA pkB id seq time' rnd body x hx _ _ _ hq _ ih =>
    simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte, Nat.add_zero]
    by_cases he : CEvent.sent A' B' id seq time' body = .sent A B n q time t
    · simp only [he, ↓reduceIte]
      simp only [CEvent.sent.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      have h0 : evs.count (.sent A' B' id seq time' body) = 0 :=
        List.count_eq_zero.mpr fun hm => by
          have := Exec.sent_seq_lt hx hm
          omega
      omega
    · simp only [he, ↓reduceIte]; simpa using ih
  | net _ ih | recv _ _ _ _ _ _ ih | outside _ _ _ _ _ ih | rotate _ _ _ _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih | skip _ _ _ ih =>
    simpa [List.count_cons] using ih

/-- **The send at a position**: an honest user composed its bytes, which are the next event, with
    a key it holds, to a key it pinned. -/
theorem Exec.send_at {evs : List CEvent} (kb : Environment.keyBinding w evs) (h : Exec w evs) {j : Nat}
    {A B : Fpr} {id : List UInt8} {q time : Nat} {body : List UInt8}
    (hj : evs.reverse[j]? = some (.sent A B id q time body)) :
    ∃ skA pkB rnd x, w.honest A ∧ w.secretKey A = some skA ∧
      (∃ skB, w.secretKey B = some skB ∧ skB.pub = pkB) ∧
      evs.reverse[j + 1]? = some (.wire x) ∧ Concrete.compose skA pkB id q time rnd body = .ok x := by
  induction h with
  | nil => simp at hj
  | @send evs A' B' skA pkB id' seq time' rnd body' x hx hA hsk hpk _ hc ih =>
    rcases getElem?_reverse_cons hj with ⟨_, hj'⟩ | ⟨_, he⟩
    · rcases getElem?_reverse_cons hj' with ⟨_, hj''⟩ | ⟨rfl, he⟩
      · obtain ⟨skA, pkB, rnd, x, h1, h2, h3, h4, h5⟩ := ih (Environment.keyBinding_tail (Environment.keyBinding_tail kb)) hj''
        exact ⟨skA, pkB, rnd, x, h1, h2, h3, getElem?_reverse_cons_of (getElem?_reverse_cons_of h4), h5⟩
      · simp only [CEvent.sent.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
        exact ⟨skA, pkB, rnd, x, hA, hsk, Exec.pins_genuine (Environment.keyBinding_tail (Environment.keyBinding_tail kb)) hx (mem_of_lookup hpk), by simp, hc⟩
    · cases he
  | rotate _ _ _ _ _ _ _ _ ih =>
    rcases getElem?_reverse_cons hj with ⟨_, hj'⟩ | ⟨_, he⟩
    · rcases getElem?_reverse_cons hj' with ⟨_, hj''⟩ | ⟨_, he⟩
      · obtain ⟨skA, pkB, rnd, x, h1, h2, h3, h4, h5⟩ := ih (Environment.keyBinding_tail (Environment.keyBinding_tail kb)) hj''
        exact ⟨skA, pkB, rnd, x, h1, h2, h3, getElem?_reverse_cons_of (getElem?_reverse_cons_of h4), h5⟩
      · cases he
    · cases he
  | net _ ih | recv _ _ _ _ _ _ ih | outside _ _ _ _ _ ih | adopt _ _ _ _ _ _ ih | unpin _ _ ih | pin _ _ ih | skip _ _ _ ih =>
    rcases getElem?_reverse_cons hj with ⟨_, hj'⟩ | ⟨_, he⟩
    · obtain ⟨skA, pkB, rnd, x, h1, h2, h3, h4, h5⟩ := ih (Environment.keyBinding_tail kb) hj'
      exact ⟨skA, pkB, rnd, x, h1, h2, h3, getElem?_reverse_cons_of h4, h5⟩
    · cases he

/-- The abstraction says the term of every send. -/
theorem says_mem_abstract {evs : List CEvent} {j : Nat} {A B : Fpr} {id : List UInt8}
    {q time : Nat} {body : List UInt8} (hj : evs.reverse[j]? = some (.sent A B id q time body)) :
    Model.Event.says (agentOf A) (agentOf B) (sentTerm (agentOf A) (agentOf B) j q time) ∈
      abstract evs := by
  induction evs with
  | nil => simp at hj
  | cons ev evs ih =>
    rw [abstract_cons]
    rcases getElem?_reverse_cons hj with ⟨_, hj'⟩ | ⟨rfl, rfl⟩
    · exact List.mem_append_right _ (ih hj')
    · exact List.mem_append_left _ (by simp [stepEvents])

/-- What the attacker has seen before a step, it has seen after inventing the step's values. -/
theorem mem_spies_gens {bad : Model.Set Model.Agent} {L : Nat} {sevs : List Model.Event}
    {x : Model.Msg} (h : x ∈ Model.spies bad sevs) : x ∈ Model.spies bad (gens L ++ sevs) :=
  Or.inr (Or.inr (Or.inr h))

/-! ## The cases proved -/

/-- **A leaked sender's messages are the attacker's.** If the sender an accepted envelope names is
    leaked, the term the message reads as is one the attacker builds. -/
theorem readDerivable_leaked (ls : Environment.localSecrecy w) {evs : List CEvent}
    (hx : Exec w evs) {skB : SecretKeyBlock} {cs : Contacts} {now : Nat} {next : Fpr → Nat}
    {x : List UInt8} {e : ByteEnvelope} {X : Model.Msg}
    (hrecv : Concrete.receive skB cs now next x = .ok e)
    (hX : readWire (readingAt w evs) skB x = .ok X) (hl : w.leaked e.fromFpr) :
    X ∈ Model.synth (Model.analz (Model.spies (badAgents w) (gens evs.length ++ abstract evs))) := by
  -- No honest user composed this envelope.
  have hpos : posOf (.sent e.fromFpr e.toFpr e.msgId e.seq e.timestamp e.body) evs = none := by
    cases hp : posOf (.sent e.fromFpr e.toFpr e.msgId e.seq e.timestamp e.body) evs with
    | none => rfl
    | some j =>
      have hm := mem_of_getElem?_reverse (posOf_spec hp).2
      exact absurd hl (ls _ (Exec.sent_honest hx hm))
  obtain ⟨key, hr⟩ := receive_readWire hrecv (readingAt w evs)
  rw [hX] at hr
  cases hr
  simp only [readingAt, envIndex, hpos, Option.getD_none, Reading.env, Model.Sym.sealed,
    Model.Sym.chatSig, Model.Sym.encodeEnv]
  -- What the attacker has.
  have hg : ∀ y, y ∈ Model.spies (badAgents w) (gens evs.length ++ abstract evs) →
      y ∈ Model.analz (Model.spies (badAgents w) (gens evs.length ++ abstract evs)) :=
    fun _ h => Model.analz.inj h
  have hsess := hg _ (Or.inl rfl : Model.Msg.key (.sess evs.length) ∈ _)
  have htext := hg _ (Or.inr (Or.inl rfl) : Model.Msg.text evs.length ∈ _)
  have hnonce := hg _ (Or.inr (Or.inr (Or.inl rfl)) : Model.Msg.nonce evs.length ∈ _)
  have hpub := hg _ (Model.initSpies_subset_spies (Or.inl ⟨agentOf (fingerprint skB.pub), rfl⟩))
  have hpri := hg _ (Model.initSpies_subset_spies
    (Model.priSK_mem_initSpies.mpr ((mem_badAgents w e.fromFpr).mpr hl)))
  exact .mpair (.crypt (.inj hsess) hpub)
    (.crypt (.sign (.mpair (.tag _) (.mpair (.agent _) (.mpair (.agent _) (.mpair (.inj hnonce)
      (.mpair (.number _) (.mpair (.number _) (.inj htext))))))) hpri) hsess)

/-- **A replay is something the attacker has seen.** The bytes of an honest send to `B`, read by
    `B` at any later step, read as the term that send put on the network. -/
theorem readDerivable_replay (hp : Trust.Contracts.Primitives) (hk : Environment.wellFormedKeys w)
    {evs : List CEvent} (kb : Environment.keyBinding w evs) (hx : Exec w evs) {B : Fpr}
    {skB : SecretKeyBlock} (hB : w.honest B) (hsk : w.secretKey B = some skB) {x : List UInt8}
    {X : Model.Msg} {j : Nat} {A : Fpr} {id : List UInt8} {q time : Nat} {body : List UInt8}
    (hj : evs.reverse[j]? = some (.sent A B id q time body))
    (hw : evs.reverse[j + 1]? = some (.wire x))
    (hX : readWire (readingAt w evs) skB x = .ok X) :
    X ∈ Model.synth (Model.analz (Model.spies (badAgents w) (gens evs.length ++ abstract evs))) := by
  obtain ⟨skA, pkB, rnd, x', hA, hskA, ⟨skB', hskB', hpub⟩, hw', hc⟩ := Exec.send_at kb hx hj
  rw [hw] at hw'
  cases hw'
  rw [hsk] at hskB'
  cases hskB'
  subst hpub
  obtain ⟨hsa, -⟩ := hk A skA hA hskA
  obtain ⟨-, k, hrb⟩ := hk B skB hB hsk
  have hfa : fingerprint skA.pub = A := w.named A skA hskA
  have hfb : fingerprint skB.pub = B := w.named B skB hsk
  have hr := compose_read hp hsa hrb hc (readingAt w evs)
  obtain ⟨s, hu⟩ := compose_unsealParts hp hrb hc
  have hpos : posOf (.sent A B id q time body) evs = some j :=
    posOf_of_count (Exec.count_sent_le_one hx ..) hj
  have hkey : sendKeyAt w evs B j = some (Bytes.toList rnd.sessionKey.val) := by
    simp [sendKeyAt, hw, sessionKeyOf, hsk, hu, Except.toOption]
  rw [hfa, hfb, hX] at hr
  simp only [readingAt, envIndex, hpos, Option.getD_some, hkey, ↓reduceIte, compose_sentTerm,
    Except.ok.injEq] at hr
  subst hr
  exact Model.synth.inj (Model.analz.inj (mem_spies_gens (Model.mem_spies_of_says
    (says_mem_abstract hj))))

/-! ## Rotation notices (Stage 44) -/

/-- The abstraction says the notice of every honest rotation. -/
theorem rotated_says_mem_abstract {A A' : Fpr} :
    ∀ {evs : List CEvent}, CEvent.rotated A A' ∈ evs →
      Model.Event.says (agentOf A) .spy (Model.rotSig (agentOf A) (agentOf A')) ∈ abstract evs
  | [], h => by cases h
  | ev :: evs, h => by
    rw [abstract_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ (by simp [stepEvents])
    · exact List.mem_append_right _ (rotated_says_mem_abstract h)

/-- **A leaked key's notices are the attacker's**: with the key, it signs any notice. -/
theorem rotationDerivable_leaked {evs : List CEvent} {A A' : Fpr} (hl : w.leaked A) :
    Model.rotSig (agentOf A) (agentOf A') ∈
      Model.synth (Model.analz (Model.spies (badAgents w) (abstract evs))) :=
  .sign (.mpair (.tag _) (Model.rotPayload_synth _ _))
    (.inj (Model.initSpies_subset_spies (Model.priSK_mem_initSpies.mpr ((mem_badAgents w A).mpr hl))))

/-- **An honest rotation is something the attacker has seen.** -/
theorem rotationDerivable_honest {evs : List CEvent} {A A' : Fpr} (hr : CEvent.rotated A A' ∈ evs) :
    Model.rotSig (agentOf A) (agentOf A') ∈
      Model.synth (Model.analz (Model.spies (badAgents w) (abstract evs))) :=
  .inj (.inj (Model.mem_spies_of_says (rotated_says_mem_abstract hr)))

/-! ## What is left (Stage 53: per run) -/

/-- **What `NoForgery` still claims**, beyond the cases proved here, at each step of the run:
    * a delivery whose sender is not leaked, of bytes that are not those of an honest send to the
      receiver: the bytes read as a term the attacker can build;
    * an adoption of a notice from a key that is not leaked, naming a successor that key never
      named: the notice is one the attacker can build.

    In a run where neither happens (every message delivered from an unleaked sender is an honest
    send's bytes, every notice adopted from an unleaked key is one it made), it holds trivially. What
    it excludes is exactly a forgery (unforgeability of Ed25519, with the chat and rotation tags) or a
    re-encryption the attacker could not have made (IND-CCA). (Not an assumption of any theorem:
    `noForgery_of_rest` shows it suffices.) -/
def NoForgeryRest (w : World) : List CEvent → Prop
  | [] => True
  | .delivered b a _ _ _ _ _ :: .wire x :: evs =>
    (¬ w.leaked a →
      (∀ j A id q time body, (CEvent.wire x :: evs).reverse[j]? = some (.sent A b id q time body) →
        (CEvent.wire x :: evs).reverse[j + 1]? ≠ some (.wire x)) →
      ∀ (skB : SecretKeyBlock) (X : Model.Msg), w.secretKey b = some skB →
        readWire (readingAt w (.wire x :: evs)) skB x = .ok X →
        X ∈ Model.synth (Model.analz (Model.spies (badAgents w)
          (gens (CEvent.wire x :: evs).length ++ abstract (.wire x :: evs))))) ∧
    NoForgeryRest w (.wire x :: evs)
  | .adopted _ a a' :: evs =>
    (¬ w.leaked a → CEvent.rotated a a' ∉ evs →
      Model.rotSig (agentOf a) (agentOf a') ∈
        Model.synth (Model.analz (Model.spies (badAgents w) (abstract evs)))) ∧
    NoForgeryRest w evs
  | _ :: evs => NoForgeryRest w evs

theorem noForgeryRest_tail {ev : CEvent} {evs : List CEvent} (h : NoForgeryRest w (ev :: evs)) :
    NoForgeryRest w evs := by
  cases ev with
  | delivered =>
    cases evs with
    | nil => trivial
    | cons ev' evs' => cases ev' <;> first | exact h.2 | exact h
  | adopted => exact h.2
  | _ => exact h

/-- **`NoForgery` is its proved cases and the rest**: under the primitive contracts, for keys as
    lean-chat makes them and genuine pins, `NoForgeryRest` of a run gives `NoForgery` of it. -/
theorem noForgery_of_rest (hp : Trust.Contracts.Primitives) (hk : Environment.wellFormedKeys w)
    (ls : Environment.localSecrecy w) {evs : List CEvent} (kb : Environment.keyBinding w evs)
    (h : Exec w evs) (hr : NoForgeryRest w evs) : DolevYao.NoForgery w evs := by
  induction h with
  | nil => trivial
  | net _ ih => exact ih (Environment.keyBinding_tail kb) (noForgeryRest_tail hr)
  | send _ _ _ _ _ _ ih => exact ih (Environment.keyBinding_tail (Environment.keyBinding_tail kb)) (noForgeryRest_tail (noForgeryRest_tail hr))
  | @recv evs B skB next x e now hx hw hB hsk hnext hrecv ih =>
    cases evs with
    | nil => cases hw
    | cons ev evs' =>
      simp only [List.head?_cons, Option.some.injEq] at hw
      subst hw
      refine ⟨fun skB' X hsk' hX => ?_, ih (Environment.keyBinding_tail kb) (noForgeryRest_tail hr)⟩
      rw [hsk] at hsk'
      cases hsk'
      by_cases hl : w.leaked e.fromFpr
      · exact readDerivable_leaked ls hx hrecv hX hl
      by_cases hrep : ∃ j A id q time body,
          (CEvent.wire x :: evs').reverse[j]? = some (.sent A B id q time body) ∧
          (CEvent.wire x :: evs').reverse[j + 1]? = some (.wire x)
      · obtain ⟨j, A, id, q, time, body, hj, hw⟩ := hrep
        exact readDerivable_replay hp hk (Environment.keyBinding_tail kb) hx hB hsk hj hw hX
      · exact hr.1 hl (fun j A id q time body hj hw => hrep ⟨j, A, id, q, time, body, hj, hw⟩) skB X hsk hX
  | outside _ _ _ _ _ ih => exact ih (Environment.keyBinding_tail kb) (noForgeryRest_tail hr)
  | skip _ _ _ ih => exact ih (Environment.keyBinding_tail kb) (noForgeryRest_tail hr)
  | rotate _ _ _ _ _ _ _ _ ih => exact ih (Environment.keyBinding_tail (Environment.keyBinding_tail kb)) (noForgeryRest_tail (noForgeryRest_tail hr))
  | @adopt evs B A A' kA skA' m r _ _ _ _ _ _ ih =>
    refine ⟨?_, ih (Environment.keyBinding_tail kb) (noForgeryRest_tail hr)⟩
    by_cases hl : w.leaked A
    · exact rotationDerivable_leaked hl
    by_cases hrot : CEvent.rotated A A' ∈ evs
    · exact rotationDerivable_honest hrot
    · exact hr.1 hl hrot
  | unpin _ _ ih => exact ih (Environment.keyBinding_tail kb) (noForgeryRest_tail hr)
  | pin _ _ ih => exact ih (Environment.keyBinding_tail kb) (noForgeryRest_tail hr)

end LeanChat.Security
