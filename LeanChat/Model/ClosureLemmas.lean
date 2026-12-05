import LeanChat.Model.Closure

/-!
# The closure lemma library (Stage 24)

Paulson's core results about `parts`, `analz` and `synth`, which the trace proofs (Stages 26–29)
use at every step.

* **Absorption.** Inserting something already seen (or extracted) changes nothing:
  `parts_insert_eq_of_mem`, `analz_insert_eq_of_mem`, and the cut rules; `analz_insert_cong`.
* **Ciphertexts under `analz`.** Inserting `crypt k x` adds only the ciphertext when the key that
  opens it (`invKey k`) is not extractable (`analz_insert_crypt`), and also what `x` gives when it
  is (`analz_insert_decrypt`); `analz_crypt_if` combines the two. (Signatures hide nothing, so
  `analz_insert_sign` in `Model.Closure` needs no condition.)
* **The operators together.** `parts (synth H) = parts H ∪ synth H`,
  `analz (synth H) = analz H ∪ synth H`, `analz (synth G ∪ H) = analz (G ∪ H) ∪ synth G`, and
  `synth (analz (synth (analz H))) = synth (analz H)`.
* **Fake messages.** What the attacker sends (`X ∈ synth (analz H)`) teaches it nothing new:
  `synth_analz_insert_eq`. Its parts are already parts of `H` or buildable (`fake_parts_insert`),
  and so it adds no key, no nonce, no text, and no signature or ciphertext the attacker could not
  make (`fake_parts_key`, `fake_parts_nonce`, `fake_parts_text`, `fake_parts_sign`,
  `fake_parts_crypt`). These are the
  `fake` cases of every trace induction.
* **`keysFor`.** `keysFor_synth` and `keysFor_parts_insert`.

The `example`s at the end show typical use: computing what the attacker learns from a chat message
with `simp`, and the shape of a `fake` case.
-/

namespace LeanChat.Model

open Set

variable {G H : Set Msg} {x y X : Msg}

/-! ## Absorption -/

theorem parts_insert_subset : insert x (parts H) ⊆ parts (insert x H) :=
  insert_subset_iff.mpr ⟨parts.inj (mem_insert _ _), parts_mono (subset_insert _ _)⟩

theorem parts_insert_eq_of_mem (h : x ∈ parts H) : parts (insert x H) = parts H :=
  Subset.antisymm (parts_trans (insert_subset_iff.mpr ⟨h, parts_increasing⟩))
    (parts_mono (subset_insert _ _))

theorem parts_cut (hy : y ∈ parts (insert x H)) (hx : x ∈ parts H) : y ∈ parts H :=
  parts_insert_eq_of_mem hx ▸ hy

/-- So that the insertion rules compute the parts of a single term. -/
@[simp] theorem parts_singleton : parts {x} = parts (insert x ∅) := by
  rw [singleton_eq_insert_empty]

theorem parts_insert2 : parts (insert x (insert y H)) = parts {x} ∪ parts {y} ∪ parts H := by
  rw [parts_insert, parts_insert, union_assoc]

theorem parts_insert_subset_union (h : x ∈ G) : parts (insert x H) ⊆ parts G ∪ parts H := by
  rw [← parts_union]
  exact parts_mono (insert_subset_iff.mpr ⟨Or.inl h, subset_union_right _ _⟩)

theorem analz_insert_eq_of_mem (h : x ∈ analz H) : analz (insert x H) = analz H :=
  Subset.antisymm (analz_trans (insert_subset_iff.mpr ⟨h, analz_increasing⟩))
    (analz_mono (subset_insert _ _))

theorem analz_cut (hy : y ∈ analz (insert x H)) (hx : x ∈ analz H) : y ∈ analz H :=
  analz_insert_eq_of_mem hx ▸ hy

theorem analz_analz_union : analz (analz G ∪ H) = analz (G ∪ H) :=
  Subset.antisymm
    (analz_trans (union_subset_iff.mpr
      ⟨analz_mono (subset_union_left _ _), fun _ h => analz.inj (Or.inr h)⟩))
    (analz_mono (union_mono analz_increasing (Subset.refl _)))

theorem analz_subset_cong (h : analz G ⊆ analz H) : analz (insert x G) ⊆ analz (insert x H) :=
  analz_trans (insert_subset_iff.mpr ⟨analz.inj (mem_insert _ _),
    fun _ hg => analz_mono (subset_insert _ _) (h (analz.inj hg))⟩)

/-- Sets that give the same extractable terms still do after inserting the same term. -/
theorem analz_insert_cong (h : analz G = analz H) : analz (insert x G) = analz (insert x H) :=
  Subset.antisymm (analz_subset_cong (h ▸ Subset.refl _)) (analz_subset_cong (h ▸ Subset.refl _))

/-! ## Ciphertexts under `analz` -/

/-- Inserting a ciphertext whose key is not extractable adds just the ciphertext. -/
theorem analz_insert_crypt {k : Key} (hk : Msg.key (invKey k) ∉ analz H) :
    analz (insert (.crypt k x) H) = insert (.crypt k x) (analz H) := by
  apply Subset.antisymm _ analz_insert_subset
  intro z hz
  induction hz with
  | inj h => exact h.elim Or.inl (fun h => Or.inr (analz.inj h))
  | fst _ ih =>
    rcases ih with e | h
    · cases e
    · exact Or.inr (analz.fst h)
  | snd _ ih =>
    rcases ih with e | h
    · cases e
    · exact Or.inr (analz.snd h)
  | decrypt _ _ ihc ihk =>
    rcases ihk with e | hkey
    · cases e
    rcases ihc with e | hc
    · cases e; exact absurd hkey hk
    · exact Or.inr (analz.decrypt hc hkey)
  | signed _ ih =>
    rcases ih with e | h
    · cases e
    · exact Or.inr (analz.signed h)

/-- Inserting a ciphertext whose key is extractable adds the ciphertext and what its body gives. -/
theorem analz_insert_decrypt {k : Key} (hk : Msg.key (invKey k) ∈ analz H) :
    analz (insert (.crypt k x) H) = insert (.crypt k x) (analz (insert x H)) := by
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | inj h => exact h.elim Or.inl (fun h => Or.inr (analz.inj (Or.inr h)))
    | fst _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (analz.fst h)
    | snd _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (analz.snd h)
    | decrypt _ _ ihc ihk =>
      rcases ihk with e | hkey
      · cases e
      rcases ihc with e | hc
      · cases e; exact Or.inr (analz.inj (mem_insert _ _))
      · exact Or.inr (analz.decrypt hc hkey)
    | signed _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (analz.signed h)
  · have hp : Msg.crypt k x ∈ analz (insert (.crypt k x) H) := analz.inj (mem_insert _ _)
    refine insert_subset_iff.mpr ⟨hp, analz_trans ?_⟩
    exact insert_subset_iff.mpr ⟨analz.decrypt hp (analz_mono (subset_insert _ _) hk),
      fun _ h => analz.inj (mem_insert_of_mem _ h)⟩

open Classical in
/-- Both cases of inserting a ciphertext. -/
theorem analz_crypt_if {k : Key} :
    analz (insert (.crypt k x) H) =
      if Msg.key (invKey k) ∈ analz H then insert (.crypt k x) (analz (insert x H))
      else insert (.crypt k x) (analz H) := by
  split
  · exact analz_insert_decrypt ‹_›
  · exact analz_insert_crypt ‹_›

/-- Whether or not the key is known, a ciphertext gives at most itself and what its body gives. -/
theorem analz_insert_crypt_subset {k : Key} :
    analz (insert (.crypt k x) H) ⊆ insert (.crypt k x) (analz (insert x H)) := by
  by_cases hk : Msg.key (invKey k) ∈ analz H
  · rw [analz_insert_decrypt hk]; exact Subset.refl _
  · rw [analz_insert_crypt hk]; exact insert_mono (analz_mono (subset_insert _ _))

/-! ## `parts`, `analz` and `synth` together -/

/-- The parts of what can be built: parts of `H`, or built. -/
@[simp] theorem parts_synth : parts (synth H) = parts H ∪ synth H := by
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | inj h => exact Or.inr h
    | fst _ ih =>
      rcases ih with h | h
      · exact Or.inl (parts.fst h)
      rcases mpair_mem_synth.mp h with h | ⟨h, _⟩
      · exact Or.inl (parts.fst (parts.inj h))
      · exact Or.inr h
    | snd _ ih =>
      rcases ih with h | h
      · exact Or.inl (parts.snd h)
      rcases mpair_mem_synth.mp h with h | ⟨_, h⟩
      · exact Or.inl (parts.snd (parts.inj h))
      · exact Or.inr h
    | body _ ih =>
      rcases ih with h | h
      · exact Or.inl (parts.body h)
      rcases crypt_mem_synth.mp h with h | ⟨h, _⟩
      · exact Or.inl (parts.body (parts.inj h))
      · exact Or.inr h
    | signed _ ih =>
      rcases ih with h | h
      · exact Or.inl (parts.signed h)
      rcases sign_mem_synth.mp h with h | ⟨h, _⟩
      · exact Or.inl (parts.signed (parts.inj h))
      · exact Or.inr h
  · exact union_subset_iff.mpr ⟨parts_mono synth_increasing, parts_increasing⟩

/-- Analysing built terms next to other terms: what the originals give, or built terms. -/
theorem analz_synth_union : analz (synth G ∪ H) = analz (G ∪ H) ∪ synth G := by
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | inj h => exact h.elim Or.inr (fun h => Or.inl (analz.inj (Or.inr h)))
    | fst _ ih =>
      rcases ih with h | h
      · exact Or.inl (analz.fst h)
      rcases mpair_mem_synth.mp h with h | ⟨h, _⟩
      · exact Or.inl (analz.fst (analz.inj (Or.inl h)))
      · exact Or.inr h
    | snd _ ih =>
      rcases ih with h | h
      · exact Or.inl (analz.snd h)
      rcases mpair_mem_synth.mp h with h | ⟨_, h⟩
      · exact Or.inl (analz.snd (analz.inj (Or.inl h)))
      · exact Or.inr h
    | decrypt _ _ ihc ihk =>
      have hk := ihk.elim id (fun h => analz.inj (Or.inl (key_mem_synth.mp h)))
      rcases ihc with h | h
      · exact Or.inl (analz.decrypt h hk)
      rcases crypt_mem_synth.mp h with h | ⟨h, _⟩
      · exact Or.inl (analz.decrypt (analz.inj (Or.inl h)) hk)
      · exact Or.inr h
    | signed _ ih =>
      rcases ih with h | h
      · exact Or.inl (analz.signed h)
      rcases sign_mem_synth.mp h with h | ⟨h, _⟩
      · exact Or.inl (analz.signed (analz.inj (Or.inl h)))
      · exact Or.inr h
  · exact union_subset_iff.mpr ⟨analz_mono (union_mono synth_increasing (Subset.refl _)),
      fun _ h => analz.inj (Or.inl h)⟩

/-- Analysing what can be built gives nothing that cannot be extracted or built. -/
@[simp] theorem analz_synth : analz (synth H) = analz H ∪ synth H := by
  have h := @analz_synth_union H ∅
  rwa [union_empty, union_empty] at h

theorem parts_synth_analz : parts (synth (analz H)) = parts H ∪ synth (analz H) := by
  rw [parts_synth, parts_analz]

@[simp] theorem analz_synth_analz : analz (synth (analz H)) = synth (analz H) := by
  rw [analz_synth, analz_idem]
  exact union_eq_right synth_increasing

@[simp] theorem synth_analz_idem : synth (analz (synth (analz H))) = synth (analz H) := by
  rw [analz_synth_analz, synth_idem]

theorem synth_analz_mono (h : G ⊆ H) : synth (analz G) ⊆ synth (analz H) :=
  synth_mono (analz_mono h)

/-! ## Fake messages -/

/-- The parts of a fake message are parts of `H` or can be built. -/
theorem fake_parts_insert (hX : X ∈ synth (analz H)) :
    parts (insert X H) ⊆ synth (analz H) ∪ parts H := by
  intro z hz
  rw [parts_insert] at hz
  rcases hz with hz | hz
  · have : z ∈ parts (synth (analz H)) := parts_mono (singleton_subset_iff.mpr hX) hz
    rw [parts_synth_analz] at this
    exact this.elim Or.inr Or.inl
  · exact Or.inr hz

/-- What a fake message, built from what `G` gives, lets the attacker extract next to `H`. -/
theorem fake_analz_insert (hX : X ∈ synth (analz G)) :
    analz (insert X H) ⊆ synth (analz G) ∪ analz (G ∪ H) := by
  intro z hz
  have h : insert X H ⊆ synth (analz G) ∪ H :=
    insert_subset_iff.mpr ⟨Or.inl hX, subset_union_right _ _⟩
  have hz := analz_mono h hz
  rw [analz_synth_union, analz_analz_union] at hz
  exact hz.elim Or.inr Or.inl

/-- Everything extractable after a fake message could already be built. -/
theorem fake_analz_insert_self (hX : X ∈ synth (analz H)) :
    analz (insert X H) ⊆ synth (analz H) := by
  intro z hz
  have hz := fake_analz_insert hX hz
  rw [union_self] at hz
  exact hz.elim id (fun h => synth.inj h)

/-- A fake message teaches the attacker nothing: it can build exactly what it could before. -/
theorem synth_analz_insert_eq (hX : X ∈ synth (analz H)) :
    synth (analz (insert X H)) = synth (analz H) :=
  Subset.antisymm (synth_trans (fake_analz_insert_self hX))
    (synth_analz_mono (subset_insert _ _))

/-- A fake message reveals no new key. -/
theorem fake_analz_key {k : Key} (hX : X ∈ synth (analz H)) :
    Msg.key k ∈ analz (insert X H) ↔ Msg.key k ∈ analz H :=
  ⟨fun h => key_mem_synth.mp (fake_analz_insert_self hX h), fun h => analz_mono (subset_insert _ _) h⟩

/-- A fake message reveals no new nonce. -/
theorem fake_analz_nonce {n : Nat} (hX : X ∈ synth (analz H)) :
    Msg.nonce n ∈ analz (insert X H) ↔ Msg.nonce n ∈ analz H :=
  ⟨fun h => nonce_mem_synth.mp (fake_analz_insert_self hX h),
   fun h => analz_mono (subset_insert _ _) h⟩

/-- A fake message contains no key that was not already a part of the traffic. -/
theorem fake_parts_key {k : Key} (hX : X ∈ synth (analz H)) :
    Msg.key k ∈ parts (insert X H) ↔ Msg.key k ∈ parts H :=
  ⟨fun h => (fake_parts_insert hX h).elim
      (fun h => analz_subset_parts (key_mem_synth.mp h)) id,
   fun h => parts_mono (subset_insert _ _) h⟩

/-- A fake message contains no nonce that was not already a part of the traffic. -/
theorem fake_parts_nonce {n : Nat} (hX : X ∈ synth (analz H)) :
    Msg.nonce n ∈ parts (insert X H) ↔ Msg.nonce n ∈ parts H :=
  ⟨fun h => (fake_parts_insert hX h).elim
      (fun h => analz_subset_parts (nonce_mem_synth.mp h)) id,
   fun h => parts_mono (subset_insert _ _) h⟩

/-- A fake message reveals no new text. -/
theorem fake_analz_text {n : Nat} (hX : X ∈ synth (analz H)) :
    Msg.text n ∈ analz (insert X H) ↔ Msg.text n ∈ analz H :=
  ⟨fun h => text_mem_synth.mp (fake_analz_insert_self hX h),
   fun h => analz_mono (subset_insert _ _) h⟩

/-- A fake message contains no text that was not already a part of the traffic. -/
theorem fake_parts_text {n : Nat} (hX : X ∈ synth (analz H)) :
    Msg.text n ∈ parts (insert X H) ↔ Msg.text n ∈ parts H :=
  ⟨fun h => (fake_parts_insert hX h).elim
      (fun h => analz_subset_parts (text_mem_synth.mp h)) id,
   fun h => parts_mono (subset_insert _ _) h⟩

/-- Without `a`'s signing key, a fake message contains no new signature by `a`. -/
theorem fake_parts_sign {a : Agent} (hX : X ∈ synth (analz H))
    (hk : Msg.key (.priSK a) ∉ analz H) (h : Msg.sign a x ∈ parts (insert X H)) :
    Msg.sign a x ∈ parts H := by
  rcases fake_parts_insert hX h with h | h
  · rcases sign_mem_synth.mp h with h | ⟨_, h⟩
    · exact analz_subset_parts h
    · exact absurd h hk
  · exact h

/-- Without the key `k`, a fake message contains no new ciphertext under `k`. -/
theorem fake_parts_crypt {k : Key} (hX : X ∈ synth (analz H))
    (hk : Msg.key k ∉ analz H) (h : Msg.crypt k x ∈ parts (insert X H)) :
    Msg.crypt k x ∈ parts H := by
  rcases fake_parts_insert hX h with h | h
  · rcases crypt_mem_synth.mp h with h | ⟨_, h⟩
    · exact analz_subset_parts h
    · exact absurd h hk
  · exact h

/-! ## `keysFor` -/

/-- The keys that open something buildable: those that open something had, and the inverses of
    keys had (the attacker can encrypt under any key it has). -/
theorem keysFor_synth {k : Key} :
    k ∈ keysFor (synth H) ↔ k ∈ keysFor H ∨ Msg.key (invKey k) ∈ H :=
  ⟨fun ⟨z, h⟩ => (crypt_mem_synth.mp h).elim (fun h => Or.inl ⟨z, h⟩) (fun ⟨_, h⟩ => Or.inr h),
   fun h => h.elim (fun ⟨z, h⟩ => ⟨z, synth.inj h⟩)
     (fun h => ⟨.agent .spy, synth.crypt (synth.agent _) h⟩)⟩

theorem keysFor_mono_parts : keysFor H ⊆ keysFor (parts H) := keysFor_mono parts_increasing

/-- A key that opens a part of a fake message opens a part of the traffic, or its inverse is in
    the traffic (the attacker encrypted under it). -/
theorem keysFor_parts_insert {k : Key} (hK : k ∈ keysFor (parts (insert X G)))
    (hX : X ∈ synth (analz H)) :
    k ∈ keysFor (parts (G ∪ H)) ∨ Msg.key (invKey k) ∈ parts H := by
  obtain ⟨z, hz⟩ := hK
  rw [parts_union]
  rw [parts_insert] at hz
  rcases hz with hz | hz
  · have : Msg.crypt (invKey k) z ∈ parts (synth (analz H)) :=
      parts_mono (singleton_subset_iff.mpr hX) hz
    rw [parts_synth_analz] at this
    rcases this with h | h
    · exact Or.inl ⟨z, Or.inr h⟩
    rcases crypt_mem_synth.mp h with h | ⟨_, h⟩
    · exact Or.inl ⟨z, Or.inr (analz_subset_parts h)⟩
    · exact Or.inr (analz_subset_parts h)
  · exact Or.inl ⟨z, Or.inl hz⟩

/-! ## Examples -/

/-- A chat message as the attacker sees it (§2.2, simplified): the session key encrypted to Bob, and
    Alice's chat-tagged signature on the text encrypted under the session key. -/
private def chatMsg : Msg :=
  ⦃.crypt (.pubEK (.user 2)) (.key (.sess 7)),
   .crypt (.sess 7) (.sign (.user 1) ⦃.tag .chat, .text 5⦄)⦄

/-- The attacker, who knows every public key and its own private keys, learns neither the session
    key nor the text. Each `analz` step is computed by the rewrite rules. -/
example : Msg.text 5 ∉ analz (insert chatMsg
    {.key (.pubEK (.user 2)), .key (.priEK .spy)}) ∧
    Msg.key (.sess 7) ∉ analz (insert chatMsg
    {.key (.pubEK (.user 2)), .key (.priEK .spy)}) := by
  have h0 : analz ({.key (.pubEK (.user 2)), .key (.priEK .spy)} : Set Msg) =
      {.key (.pubEK (.user 2)), .key (.priEK .spy)} := by
    apply Subset.antisymm _ analz_increasing
    intro z hz
    induction hz with
    | inj h => exact h
    | fst _ ih | snd _ ih | signed _ ih => rcases ih with e | e <;> cases e
    | decrypt _ _ ihc _ => rcases ihc with e | e <;> cases e
  have h1 : analz (insert (.crypt (.sess 7) (.sign (.user 1) ⦃.tag .chat, .text 5⦄))
      ({.key (.pubEK (.user 2)), .key (.priEK .spy)} : Set Msg)) =
      insert (.crypt (.sess 7) (.sign (.user 1) ⦃.tag .chat, .text 5⦄))
        {.key (.pubEK (.user 2)), .key (.priEK .spy)} := by
    rw [analz_insert_crypt (by rw [h0]; simp), h0]
  have h2 : analz (insert chatMsg {.key (.pubEK (.user 2)), .key (.priEK .spy)}) =
      insert chatMsg (insert (.crypt (.pubEK (.user 2)) (.key (.sess 7)))
        (insert (.crypt (.sess 7) (.sign (.user 1) ⦃.tag .chat, .text 5⦄))
          {.key (.pubEK (.user 2)), .key (.priEK .spy)})) := by
    rw [chatMsg, analz_insert_mpair, analz_insert_crypt (by rw [h1]; simp), h1]
  rw [h2]
  simp [chatMsg]

/-- The shape of a `fake` case: if Alice's signing key is not extractable, a signature by Alice
    in the traffic after a fake message was already there. -/
example (hX : X ∈ synth (analz H)) (hk : Msg.key (.priSK (.user 1)) ∉ analz H)
    (h : Msg.sign (.user 1) ⦃.tag .chat, x⦄ ∈ parts (insert X H)) :
    Msg.sign (.user 1) ⦃.tag .chat, x⦄ ∈ parts H :=
  fake_parts_sign hX hk h

/-- A fake message does not reveal a session key. -/
example (hX : X ∈ synth (analz H)) (hk : Msg.key (.sess 7) ∉ analz H) :
    Msg.key (.sess 7) ∉ analz (insert X H) := by
  rwa [fake_analz_key hX]

end LeanChat.Model
