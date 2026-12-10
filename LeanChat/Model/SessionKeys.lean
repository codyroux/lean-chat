import LeanChat.Model.KeySecrecy

/-!
# Session-key secrecy (`docs/PLAN.md` §6.3, Stage 27)

The session key of a message sent to an honest recipient is never learned by the attacker
(`sessKey_secret`), whatever else happens in the run. As in Stage 26, everything holds for
`Run rcv bad` with any receive function.

The proof has two halves (PLAN's "single-message lemma" and "trace induction"):

* **One sealed message.** What the attacker learns from `sealed B k s`, next to what it has:
  the message and its two ciphertexts if it lacks `B`'s private key and the session key
  (`analz_insert_sealed`); also the session key and what `s` gives if it has `B`'s private key
  (`analz_insert_sealed_open`). For the message an honest `send` puts on the wire, with a fresh
  session key, the keys learned are those known before, plus the session key exactly when the
  recipient is compromised (`analz_send_key`).
* **The trace.** Paulson needs `analz_image_freshK` because his session keys travel under other
  session keys. Here honest messages carry only their own, fresh, session key, and the attacker
  sends only what it can build, so each step can be computed exactly. Two invariants make that
  possible: no ciphertext in the traffic is under an unused key (`key_used_of_crypt`), so a fresh
  key opens nothing (`analz_insert_fresh`); and a fresh session key has not been learned.

The statement names the send through the trace's shape: a `sent` event lies just below the
message its `send` put on the wire (`sent_suffix`). A `says` event alone would not do: when `spy`
is honest, the attacker's own `says spy B …` events look like honest ones. The corollary from a
`sent` event is `sent_sessKey_secret`. Sharpness: the session key of a message to a compromised
agent is learned (`sessKey_analz_of_bad`).
-/

namespace LeanChat.Model

open Set Protocol Sym

/-! ## One sealed message -/

section Single

variable {H : Set Msg} {B : Agent} {k : Nat} {s : Msg}

/-- **Sealed to an honest recipient**, under a session key the attacker lacks: it learns the message
    and its two ciphertexts, and nothing more. -/
theorem analz_insert_sealed (hB : Msg.key (.priEK B) ∉ analz H) (hk : Msg.key (.sess k) ∉ analz H) :
    analz (insert (sealed B k s) H) =
      insert (sealed B k s) (insert (.crypt (.pubEK B) (.key (.sess k)))
        (insert (.crypt (.sess k) s) (analz H))) := by
  have h2 : analz (insert (.crypt (.sess k) s) H) = insert (.crypt (.sess k) s) (analz H) :=
    analz_insert_crypt (by simpa using hk)
  have h1 : Msg.key (invKey (.pubEK B)) ∉ analz (insert (.crypt (.sess k) s) H) := by
    rw [h2]
    rintro (e | h)
    · cases e
    · exact hB h
  rw [sealed, analz_insert_mpair, analz_insert_crypt h1, h2]

/-- **Sealed to a compromised recipient**, whose private key the attacker has: it also learns the
    session key and what the sealed term gives (provided the session key opens nothing else). -/
theorem analz_insert_sealed_open (hB : Msg.key (.priEK B) ∈ analz H)
    (hk : Key.sess k ∉ keysFor (analz (insert s H))) :
    analz (insert (sealed B k s) H) =
      insert (sealed B k s) (insert (.crypt (.pubEK B) (.key (.sess k)))
        (insert (.crypt (.sess k) s) (insert (.key (.sess k)) (analz (insert s H))))) := by
  have h1 : Msg.key (invKey (.pubEK B)) ∈ analz (insert (.crypt (.sess k) s) H) :=
    analz_mono (subset_insert _ _) hB
  have h2 : Msg.key (invKey (.sess k)) ∈ analz (insert (.key (.sess k)) H) :=
    analz.inj (mem_insert _ _)
  rw [sealed, analz_insert_mpair, analz_insert_decrypt h1,
    insert_comm (Msg.key (.sess k)) (Msg.crypt (.sess k) s) H, analz_insert_decrypt h2,
    insert_comm s (Msg.key (.sess k)) H, analz_insert_key hk]

/-- A chat signature on an envelope holds no ciphertext and no key: what the attacker learns from it
    opens nothing new. -/
theorem keysFor_analz_insert_chatSig (A : Agent) (e : Env) :
    keysFor (analz (insert (chatSig A (encodeEnv e)) H)) = keysFor (analz H) := by
  simp [chatSig, encodeEnv]

theorem key_mem_analz_insert_chatSig {A : Agent} {e : Env} {K : Key} :
    Msg.key K ∈ analz (insert (chatSig A (encodeEnv e)) H) ↔ Msg.key K ∈ analz H := by
  simp [chatSig, encodeEnv]

end Single

/-! ## Unused keys -/

variable {rcv : Receiver} {bad : Set Agent} {evs : List Event}

/-- Long-term keys count as used from the start. -/
theorem longTerm_used {k : Key} (hk : k.LongTerm) : Msg.key k ∈ used evs := by
  induction evs with
  | nil => exact ⟨k, rfl, hk⟩
  | cons ev evs ih => exact used_mono ev ih

/-- What was said is seen by the attacker. -/
theorem mem_spies_of_says {a b : Agent} {x : Msg} (h : Event.says a b x ∈ evs) : x ∈ spies bad evs := by
  induction evs with
  | nil => cases h
  | cons ev evs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact mem_insert _ _
    · exact spies_mono ev (ih h)

/-- A ciphertext in a fake message is in the traffic already, or under a key the attacker has. -/
private theorem crypt_used_of_fake {K : Key} {x X : Msg} (hX : X ∈ synth (analz (spies bad evs)))
    (ih : Msg.crypt K x ∈ parts (spies bad evs) → Msg.key K ∈ used evs)
    (hc : Msg.crypt K x ∈ parts (insert X (spies bad evs))) : Msg.key K ∈ used evs := by
  rcases fake_parts_insert hX hc with hc | hc
  · rcases crypt_mem_synth.mp hc with hc | ⟨_, hk⟩
    · exact ih (analz_subset_parts hc)
    · exact parts_spies_subset_used (analz_subset_parts hk)
  · exact ih hc

/-- **No ciphertext under an unused key**: whoever made a ciphertext had its key. -/
theorem key_used_of_crypt (h : Run rcv bad evs) {K : Key} {x : Msg}
    (hc : Msg.crypt K x ∈ parts (spies bad evs)) : Msg.key K ∈ used evs := by
  induction h with
  | nil =>
    simp only [spies_nil, parts_initSpies] at hc
    obtain ⟨_, e, _⟩ := mem_initSpies hc; cases e
  | fake _ hX ih =>
    rw [spies_says] at hc
    exact used_mono _ (crypt_used_of_fake hX ih hc)
  | gen _ hx _ ih =>
    rw [spies_gen, parts_insert_atom hx.atomic] at hc
    rcases hc with e | hc
    · have := hx.atomic; rw [← e] at this; exact this.elim
    · exact used_mono _ (ih hc)
  | send _ _ _ _ _ _ hX ih =>
    rw [compose_eq] at hX; cases hX
    simp only [spies_says, spies_sent] at hc
    simp [sealed, chatSig, encodeEnv] at hc
    rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ | hc
    · exact longTerm_used trivial
    · simp [sealed]
    · exact used_mono _ (used_mono _ (ih hc))
  | recv _ _ _ _ ih | skip _ _ _ ih => exact used_mono _ (ih (by simpa using hc))
  | oracle _ _ hX ih =>
    rw [spies_says, parts_insert_sign] at hc
    rcases hc with e | hc
    · cases e
    · exact used_mono _ (crypt_used_of_fake (synth.mpair (synth.tag _) hX) ih hc)
  | rotate _ _ _ ih =>
    rw [spies_says, rotSig, parts_insert_sign] at hc
    rcases hc with e | hc
    · cases e
    · exact used_mono _ (crypt_used_of_fake (synth.mpair (synth.tag _) (rotPayload_synth _ _)) ih hc)
  | adopt _ _ _ ih => exact used_mono _ (ih (by simpa using hc))

/-- An unused key opens nothing the attacker has. -/
theorem not_mem_keysFor_of_unused (h : Run rcv bad evs) {k : Nat}
    (hk : Msg.key (.sess k) ∉ used evs) : Key.sess k ∉ keysFor (analz (spies bad evs)) :=
  fun ⟨_, hc⟩ => hk (key_used_of_crypt h (analz_subset_parts hc))

/-- **A fresh value teaches nothing else**: inserting what `gen` may invent adds just that value. -/
theorem analz_insert_fresh (h : Run rcv bad evs) {x : Msg} (hx : x.Inventable) (hu : x ∉ used evs) :
    analz (insert x (spies bad evs)) = insert x (analz (spies bad evs)) := by
  refine analz_insert_atom hx.atomic fun K e => ?_
  subst e
  cases K with
  | sess j => exact not_mem_keysFor_of_unused h hu
  | _ => exact hx.elim

/-- **The message of a `send`.** With a fresh session key, the attacker learns the keys it knew, plus
    the session key exactly when the recipient is compromised. -/
theorem analz_send_key (h : Run rcv bad evs) {A B : Agent} {k : Nat} {e : Env}
    (hk : Msg.key (.sess k) ∉ used evs) {K : Key} :
    Msg.key K ∈ analz (insert (sealed B k (chatSig A (encodeEnv e))) (spies bad evs)) ↔
      Msg.key K ∈ analz (spies bad evs) ∨ (K = .sess k ∧ B ∈ bad) := by
  by_cases hB : B ∈ bad
  · have hkf : Key.sess k ∉ keysFor (analz (insert (chatSig A (encodeEnv e)) (spies bad evs))) := by
      rw [keysFor_analz_insert_chatSig]; exact not_mem_keysFor_of_unused h hk
    rw [analz_insert_sealed_open ((priEK_analz_spies h).mpr hB) hkf]
    simp only [mem_insert_iff, sealed, reduceCtorEq, false_or, Msg.key.injEq,
      key_mem_analz_insert_chatSig]
    simp [hB, or_comm]
  · rw [analz_insert_sealed (fun h' => hB ((priEK_analz_spies h).mp h'))
      (not_mem_analz_spies_of_fresh hk)]
    simp [sealed, hB]

/-! ## Where a `send` is in the trace -/

/-- A run never starts with a `sent` event: its `send` covers it with the message. -/
theorem head_ne_sent (h : Run rcv bad evs) {A B : Agent} {n q time t : Nat} {evs₀ : List Event} :
    evs ≠ Event.sent A B n q time t :: evs₀ := by
  cases h <;> simp

/-- **Each `sent` event lies just below the message its `send` put on the wire.** -/
theorem sent_suffix (h : Run rcv bad evs) {A B : Agent} {n q time t : Nat}
    (hs : Event.sent A B n q time t ∈ evs) :
    ∃ k evs₀, Event.says A B (sealed B k (chatSig A (encodeEnv ⟨A, B, n, q, time, t⟩))) ::
      Event.sent A B n q time t :: evs₀ <:+ evs := by
  induction h with
  | nil => cases hs
  | @send evs A' B' n' q' time' k t' X _ _ _ _ _ _ hX ih =>
    rw [compose_eq] at hX; cases hX
    simp only [List.mem_cons, Event.sent.injEq, reduceCtorEq, false_or] at hs
    rcases hs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | hs
    · exact ⟨k, evs, List.suffix_refl _⟩
    · obtain ⟨k, evs₀, hsuf⟩ := ih hs
      exact ⟨k, evs₀, hsuf.trans ((List.suffix_cons _ _).trans (List.suffix_cons _ _))⟩
  | fake _ _ ih | gen _ _ _ ih | recv _ _ _ _ ih | oracle _ _ _ ih | rotate _ _ _ ih | adopt _ _ _ ih | skip _ _ _ ih =>
    simp only [List.mem_cons, reduceCtorEq, false_or] at hs
    obtain ⟨k, evs₀, hsuf⟩ := ih hs
    exact ⟨k, evs₀, hsuf.trans (List.suffix_cons _ _)⟩

/-! ## Session-key secrecy -/

/-- The session key of a message on the wire is used. -/
theorem sess_used_of_says {a b B : Agent} {k : Nat} {s : Msg}
    (h : Event.says a b (sealed B k s) ∈ evs) : Msg.key (.sess k) ∈ used evs :=
  used_of_says h (parts.body (parts.fst (parts.inj rfl)))

/-- **Session-key secrecy**: the session key of a message sent to an honest recipient is never
    learned. The send is named by the trace's shape (`sent_suffix`). -/
theorem sessKey_secret (h : Run rcv bad evs) {A B : Agent} {n q time t k : Nat} {s : Msg}
    {evs₀ : List Event} (hB : B ∉ bad)
    (hs : Event.says A B (sealed B k s) :: Event.sent A B n q time t :: evs₀ <:+ evs) :
    Msg.key (.sess k) ∉ analz (spies bad evs) := by
  induction h with
  | nil => exact absurd hs.length_le (by simp)
  | fake hr hX ih =>
    rcases List.suffix_cons_iff.mp hs with e | hs
    · cases e; exact absurd rfl (head_ne_sent hr)
    · rw [spies_says, fake_analz_key hX]; exact ih hs
  | gen hr hx hu ih =>
    rcases List.suffix_cons_iff.mp hs with e | hs
    · cases e
    · rw [spies_gen, analz_insert_fresh hr hx hu]
      rintro (e | hk)
      · exact hu (e ▸ sess_used_of_says (hs.subset (List.mem_cons_self ..)))
      · exact ih hs hk
  | @send evs A' B' n' q' time' k' t' X hr _ _ hk' _ _ hX ih =>
    rw [compose_eq] at hX; cases hX
    rw [spies_says, spies_sent, analz_send_key hr hk']
    rcases List.suffix_cons_iff.mp hs with e | hs
    · simp only [List.cons.injEq, Event.says.injEq, sealed, Msg.mpair.injEq, Msg.crypt.injEq,
        Msg.key.injEq, Key.sess.injEq, Key.pubEK.injEq] at e
      obtain ⟨⟨rfl, rfl, ⟨-, rfl⟩, -⟩, -⟩ := e
      rintro (hk | ⟨-, hB'⟩)
      · exact not_mem_analz_spies_of_fresh hk' hk
      · exact hB hB'
    rcases List.suffix_cons_iff.mp hs with e | hs₂
    · cases e
    · rintro (hk | ⟨e, -⟩)
      · exact ih hs₂ hk
      · cases e; exact hk' (sess_used_of_says (hs₂.subset (List.mem_cons_self ..)))
  | recv _ _ _ _ ih | skip _ _ _ ih =>
    rcases List.suffix_cons_iff.mp hs with e | hs
    · cases e
    · simp only [spies_delivered, spies_skipped]; exact ih hs
  | oracle hr _ hX ih =>
    rcases List.suffix_cons_iff.mp hs with e | hs
    · cases e
    · rw [spies_says, analz_insert_sign]
      rintro (e | hk)
      · cases e
      · exact ih hs ((fake_analz_key (synth.mpair (synth.tag _) hX)).mp hk)
  | rotate _ _ _ ih =>
    rcases List.suffix_cons_iff.mp hs with e | hs
    · cases e
    · rw [spies_says, rotSig, analz_insert_sign]
      rintro (e | hk)
      · cases e
      · exact ih hs ((fake_analz_key (synth.mpair (synth.tag _) (rotPayload_synth _ _))).mp hk)
  | adopt _ _ _ ih =>
    rcases List.suffix_cons_iff.mp hs with e | hs
    · cases e
    · simp only [spies_adopted]; exact ih hs

/-- **The session key of every message an agent sends to an honest recipient stays secret.** -/
theorem sent_sessKey_secret (h : Run rcv bad evs) {A B : Agent} {n q time t : Nat}
    (hs : Event.sent A B n q time t ∈ evs) (hB : B ∉ bad) :
    ∃ k, Event.says A B (sealed B k (chatSig A (encodeEnv ⟨A, B, n, q, time, t⟩))) ∈ evs ∧
      Msg.key (.sess k) ∉ analz (spies bad evs) :=
  let ⟨k, _, hsuf⟩ := sent_suffix h hs
  ⟨k, hsuf.subset (List.mem_cons_self ..), sessKey_secret h hB hsuf⟩

/-- Sharpness: the session key of a message to a compromised agent is learned. -/
theorem sessKey_analz_of_bad (h : Run rcv bad evs) {a b B : Agent} {k : Nat} {s : Msg}
    (hB : B ∈ bad) (hs : Event.says a b (sealed B k s) ∈ evs) :
    Msg.key (.sess k) ∈ analz (spies bad evs) :=
  analz.decrypt (analz.fst (analz.inj (mem_spies_of_says hs))) ((priEK_analz_spies h).mpr hB)

end LeanChat.Model
