import LeanChat.Model.Msg

/-!
# What can be seen, learned and made from a set of messages (Stage 23)

Paulson's three closure operators, for the terms of `Model.Msg`:

* `parts H`: every term inside `H`, as if every ciphertext could be opened. Used to say that
  something never appears at all (an honest private key in the traffic), and to find where a
  signature came from.
* `analz H`: what can be extracted from `H` using only keys extracted from `H`: pairs split,
  signed terms read, ciphertexts opened when the key that undoes them (`invKey k`) is known. This is
  what the attacker *learns* from the traffic.
* `synth H`: what can be built from `H`: public atoms (agent names, tags, numbers), pairs,
  encryptions under keys in `H`, signatures by agents whose signing key is in `H`. With
  `synth (analz H)`, this is everything the attacker can *send*.

`keysFor H` is the set of keys that would open some ciphertext at the top level of `H`.

Proved here (unconditionally): increasing, monotone, idempotent and transitive for all three;
`analz H ⊆ parts H`, `parts (analz H) = parts H`, `analz (parts H) = parts H`; how `parts` and
`analz` change when an atom, a pair, a signature (and, for `parts`, a ciphertext) is inserted; the
inversion lemmas for `synth` (a key, a nonce, a text, a ciphertext or a signature can only be
built from what it needs). The interactions between the operators and ciphertext insertion for `analz` are
in `Model.ClosureLemmas` (Stage 24).
-/

namespace LeanChat.Model

open Set

/-- Every term inside `H`, opening every ciphertext. -/
inductive parts (H : Set Msg) : Set Msg
  | inj {x : Msg} : x ∈ H → parts H x
  | fst {x y : Msg} : parts H ⦃x, y⦄ → parts H x
  | snd {x y : Msg} : parts H ⦃x, y⦄ → parts H y
  | body {k : Key} {x : Msg} : parts H (.crypt k x) → parts H x
  | signed {a : Agent} {x : Msg} : parts H (.sign a x) → parts H x

/-- What can be extracted from `H` with the keys extracted from `H`. -/
inductive analz (H : Set Msg) : Set Msg
  | inj {x : Msg} : x ∈ H → analz H x
  | fst {x y : Msg} : analz H ⦃x, y⦄ → analz H x
  | snd {x y : Msg} : analz H ⦃x, y⦄ → analz H y
  | decrypt {k : Key} {x : Msg} : analz H (.crypt k x) → analz H (.key (invKey k)) → analz H x
  | signed {a : Agent} {x : Msg} : analz H (.sign a x) → analz H x

/-- What can be built from `H`. -/
inductive synth (H : Set Msg) : Set Msg
  | inj {x : Msg} : x ∈ H → synth H x
  | agent (a : Agent) : synth H (.agent a)
  | number (n : Nat) : synth H (.number n)
  | tag (t : Tag) : synth H (.tag t)
  | mpair {x y : Msg} : synth H x → synth H y → synth H ⦃x, y⦄
  | crypt {k : Key} {x : Msg} : synth H x → Msg.key k ∈ H → synth H (.crypt k x)
  | sign {a : Agent} {x : Msg} : synth H x → Msg.key (.priSK a) ∈ H → synth H (.sign a x)

/-- The keys that open a ciphertext at the top level of `H`. -/
def keysFor (H : Set Msg) : Set Key := fun k => ∃ x, Msg.crypt (invKey k) x ∈ H

variable {G H : Set Msg} {x y : Msg}

/-! ## `parts` -/

theorem parts_increasing : H ⊆ parts H := fun _ h => parts.inj h

theorem mem_parts_of_mem (h : x ∈ H) : x ∈ parts H := parts.inj h

/-- Everything in a part of `G` is a part of `H`, if every term of `G` is. -/
theorem parts_trans (h : G ⊆ parts H) : parts G ⊆ parts H := by
  intro z hz
  induction hz with
  | inj hx => exact h hx
  | fst _ ih => exact parts.fst ih
  | snd _ ih => exact parts.snd ih
  | body _ ih => exact parts.body ih
  | signed _ ih => exact parts.signed ih

theorem parts_mono (h : G ⊆ H) : parts G ⊆ parts H :=
  parts_trans (Subset.trans h parts_increasing)

@[simp] theorem parts_idem : parts (parts H) = parts H :=
  Subset.antisymm (parts_trans (Subset.refl _)) parts_increasing

@[simp] theorem parts_empty : parts ∅ = ∅ := by
  apply Subset.antisymm _ (empty_subset _)
  intro z hz
  induction hz with
  | inj hx => exact hx
  | fst _ ih | snd _ ih | body _ ih | signed _ ih => exact absurd ih not_mem_empty

theorem parts_union : parts (G ∪ H) = parts G ∪ parts H := by
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | inj hx => exact hx.elim (fun h => Or.inl (parts.inj h)) (fun h => Or.inr (parts.inj h))
    | fst _ ih => exact ih.elim (fun h => Or.inl (parts.fst h)) (fun h => Or.inr (parts.fst h))
    | snd _ ih => exact ih.elim (fun h => Or.inl (parts.snd h)) (fun h => Or.inr (parts.snd h))
    | body _ ih => exact ih.elim (fun h => Or.inl (parts.body h)) (fun h => Or.inr (parts.body h))
    | signed _ ih => exact ih.elim (fun h => Or.inl (parts.signed h)) (fun h => Or.inr (parts.signed h))
  · exact union_subset_iff.mpr ⟨parts_mono (subset_union_left _ _), parts_mono (subset_union_right _ _)⟩

theorem parts_insert : parts (insert x H) = parts {x} ∪ parts H := by
  rw [insert_eq_singleton_union, parts_union]

/-- Inserting an atom adds just the atom. -/
theorem parts_insert_atom (hx : x.Atomic) : parts (insert x H) = insert x (parts H) := by
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | inj h => exact h.elim Or.inl (fun h => Or.inr (parts.inj h))
    | fst _ ih =>
      rcases ih with e | h
      · subst e; exact hx.elim
      · exact Or.inr (parts.fst h)
    | snd _ ih =>
      rcases ih with e | h
      · subst e; exact hx.elim
      · exact Or.inr (parts.snd h)
    | body _ ih =>
      rcases ih with e | h
      · subst e; exact hx.elim
      · exact Or.inr (parts.body h)
    | signed _ ih =>
      rcases ih with e | h
      · subst e; exact hx.elim
      · exact Or.inr (parts.signed h)
  · exact insert_subset_iff.mpr ⟨parts.inj (mem_insert _ _), parts_mono (subset_insert _ _)⟩

@[simp] theorem parts_insert_agent (a : Agent) : parts (insert (.agent a) H) = insert (.agent a) (parts H) :=
  parts_insert_atom trivial
@[simp] theorem parts_insert_nonce (n : Nat) : parts (insert (.nonce n) H) = insert (.nonce n) (parts H) :=
  parts_insert_atom trivial
@[simp] theorem parts_insert_text (n : Nat) : parts (insert (.text n) H) = insert (.text n) (parts H) :=
  parts_insert_atom trivial
@[simp] theorem parts_insert_number (n : Nat) :
    parts (insert (.number n) H) = insert (.number n) (parts H) :=
  parts_insert_atom trivial
@[simp] theorem parts_insert_key (k : Key) : parts (insert (.key k) H) = insert (.key k) (parts H) :=
  parts_insert_atom trivial
@[simp] theorem parts_insert_tag (t : Tag) : parts (insert (.tag t) H) = insert (.tag t) (parts H) :=
  parts_insert_atom trivial

/-- Inserting a pair adds the pair and the parts of its components. -/
@[simp] theorem parts_insert_mpair :
    parts (insert ⦃x, y⦄ H) = insert ⦃x, y⦄ (parts (insert x (insert y H))) := by
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | inj h => exact h.elim Or.inl (fun h => Or.inr (parts.inj (Or.inr (Or.inr h))))
    | fst _ ih =>
      rcases ih with e | h
      · cases e; exact Or.inr (parts.inj (Or.inl rfl))
      · exact Or.inr (parts.fst h)
    | snd _ ih =>
      rcases ih with e | h
      · cases e; exact Or.inr (parts.inj (Or.inr (Or.inl rfl)))
      · exact Or.inr (parts.snd h)
    | body _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (parts.body h)
    | signed _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (parts.signed h)
  · have hp : ⦃x, y⦄ ∈ parts (insert ⦃x, y⦄ H) := parts.inj (mem_insert _ _)
    refine insert_subset_iff.mpr ⟨hp, parts_trans ?_⟩
    exact insert_subset_iff.mpr ⟨parts.fst hp, insert_subset_iff.mpr ⟨parts.snd hp,
      fun _ h => parts.inj (mem_insert_of_mem _ h)⟩⟩

/-- Inserting a ciphertext adds it and the parts of its body (`parts` opens every ciphertext). -/
@[simp] theorem parts_insert_crypt (k : Key) :
    parts (insert (.crypt k x) H) = insert (.crypt k x) (parts (insert x H)) := by
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | inj h => exact h.elim Or.inl (fun h => Or.inr (parts.inj (Or.inr h)))
    | fst _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (parts.fst h)
    | snd _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (parts.snd h)
    | body _ ih =>
      rcases ih with e | h
      · cases e; exact Or.inr (parts.inj (Or.inl rfl))
      · exact Or.inr (parts.body h)
    | signed _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (parts.signed h)
  · have hp : Msg.crypt k x ∈ parts (insert (.crypt k x) H) := parts.inj (mem_insert _ _)
    refine insert_subset_iff.mpr ⟨hp, parts_trans ?_⟩
    exact insert_subset_iff.mpr ⟨parts.body hp, fun _ h => parts.inj (mem_insert_of_mem _ h)⟩

/-- Inserting a signature adds it and the parts of what it signs. -/
@[simp] theorem parts_insert_sign (a : Agent) :
    parts (insert (.sign a x) H) = insert (.sign a x) (parts (insert x H)) := by
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | inj h => exact h.elim Or.inl (fun h => Or.inr (parts.inj (Or.inr h)))
    | fst _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (parts.fst h)
    | snd _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (parts.snd h)
    | body _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (parts.body h)
    | signed _ ih =>
      rcases ih with e | h
      · cases e; exact Or.inr (parts.inj (Or.inl rfl))
      · exact Or.inr (parts.signed h)
  · have hp : Msg.sign a x ∈ parts (insert (.sign a x) H) := parts.inj (mem_insert _ _)
    refine insert_subset_iff.mpr ⟨hp, parts_trans ?_⟩
    exact insert_subset_iff.mpr ⟨parts.signed hp, fun _ h => parts.inj (mem_insert_of_mem _ h)⟩

/-! ## `keysFor` -/

@[simp] theorem mem_keysFor {k : Key} : k ∈ keysFor H ↔ ∃ x, Msg.crypt (invKey k) x ∈ H := Iff.rfl

theorem keysFor_mono (h : G ⊆ H) : keysFor G ⊆ keysFor H := fun _ ⟨x, hx⟩ => ⟨x, h hx⟩

@[simp] theorem keysFor_empty : keysFor ∅ = ∅ :=
  Subset.antisymm (fun _ ⟨_, h⟩ => h) (empty_subset _)

theorem keysFor_union : keysFor (G ∪ H) = keysFor G ∪ keysFor H :=
  ext fun _ => ⟨fun ⟨x, h⟩ => h.elim (fun h => Or.inl ⟨x, h⟩) (fun h => Or.inr ⟨x, h⟩),
                fun h => h.elim (fun ⟨x, h⟩ => ⟨x, Or.inl h⟩) (fun ⟨x, h⟩ => ⟨x, Or.inr h⟩)⟩

/-- Inserting a term that is not a ciphertext does not change `keysFor`. -/
theorem keysFor_insert_of_not_crypt (hx : ∀ k z, x ≠ .crypt k z) : keysFor (insert x H) = keysFor H :=
  ext fun _ => ⟨fun ⟨z, h⟩ => h.elim (fun e => absurd e.symm (hx _ _)) (fun h => ⟨z, h⟩),
                fun ⟨z, h⟩ => ⟨z, Or.inr h⟩⟩

@[simp] theorem keysFor_insert_atom (hx : x.Atomic) : keysFor (insert x H) = keysFor H :=
  keysFor_insert_of_not_crypt fun _ _ e => by subst e; exact hx

@[simp] theorem keysFor_insert_mpair : keysFor (insert ⦃x, y⦄ H) = keysFor H :=
  keysFor_insert_of_not_crypt fun _ _ e => by cases e

@[simp] theorem keysFor_insert_sign (a : Agent) : keysFor (insert (.sign a x) H) = keysFor H :=
  keysFor_insert_of_not_crypt fun _ _ e => by cases e

@[simp] theorem keysFor_insert_crypt (k : Key) :
    keysFor (insert (.crypt k x) H) = insert (invKey k) (keysFor H) :=
  ext fun k' => by
    constructor
    · rintro ⟨z, e | h⟩
      · cases e; exact Or.inl (by simp)
      · exact Or.inr ⟨z, h⟩
    · rintro (e | ⟨z, h⟩)
      · subst e; exact ⟨x, Or.inl (by simp)⟩
      · exact ⟨z, Or.inr h⟩

/-! ## `analz` -/

theorem analz_increasing : H ⊆ analz H := fun _ h => analz.inj h

theorem mem_analz_of_mem (h : x ∈ H) : x ∈ analz H := analz.inj h

/-- What can be extracted from `G` can be extracted from `H`, if all of `G` can. -/
theorem analz_trans (h : G ⊆ analz H) : analz G ⊆ analz H := by
  intro z hz
  induction hz with
  | inj hx => exact h hx
  | fst _ ih => exact analz.fst ih
  | snd _ ih => exact analz.snd ih
  | decrypt _ _ ihc ihk => exact analz.decrypt ihc ihk
  | signed _ ih => exact analz.signed ih

theorem analz_mono (h : G ⊆ H) : analz G ⊆ analz H :=
  analz_trans (Subset.trans h analz_increasing)

@[simp] theorem analz_idem : analz (analz H) = analz H :=
  Subset.antisymm (analz_trans (Subset.refl _)) analz_increasing

@[simp] theorem analz_empty : analz ∅ = ∅ := by
  apply Subset.antisymm _ (empty_subset _)
  intro z hz
  induction hz with
  | inj hx => exact hx
  | fst _ ih | snd _ ih | signed _ ih => exact absurd ih not_mem_empty
  | decrypt _ _ ihc _ => exact absurd ihc not_mem_empty

/-- What can be extracted is a part. -/
theorem analz_subset_parts : analz H ⊆ parts H := by
  intro z hz
  induction hz with
  | inj hx => exact parts.inj hx
  | fst _ ih => exact parts.fst ih
  | snd _ ih => exact parts.snd ih
  | decrypt _ _ ihc _ => exact parts.body ihc
  | signed _ ih => exact parts.signed ih

@[simp] theorem parts_analz : parts (analz H) = parts H :=
  Subset.antisymm (parts_trans analz_subset_parts) (parts_mono analz_increasing)

@[simp] theorem analz_parts : analz (parts H) = parts H := by
  apply Subset.antisymm _ analz_increasing
  intro z hz
  induction hz with
  | inj hx => exact hx
  | fst _ ih => exact parts.fst ih
  | snd _ ih => exact parts.snd ih
  | decrypt _ _ ihc _ => exact parts.body ihc
  | signed _ ih => exact parts.signed ih

theorem analz_union_subset : analz G ∪ analz H ⊆ analz (G ∪ H) :=
  union_subset_iff.mpr ⟨analz_mono (subset_union_left _ _), analz_mono (subset_union_right _ _)⟩

theorem analz_insert_subset : insert x (analz H) ⊆ analz (insert x H) :=
  insert_subset_iff.mpr ⟨analz.inj (mem_insert _ _), analz_mono (subset_insert _ _)⟩

/-- Inserting an atom adds just the atom, unless it is a key that opens a ciphertext already
    extractable. -/
theorem analz_insert_atom (hx : x.Atomic) (hk : ∀ k, x = .key k → k ∉ keysFor (analz H)) :
    analz (insert x H) = insert x (analz H) := by
  apply Subset.antisymm _ analz_insert_subset
  intro z hz
  induction hz with
  | inj h => exact h.elim Or.inl (fun h => Or.inr (analz.inj h))
  | fst _ ih =>
    rcases ih with e | h
    · subst e; exact hx.elim
    · exact Or.inr (analz.fst h)
  | snd _ ih =>
    rcases ih with e | h
    · subst e; exact hx.elim
    · exact Or.inr (analz.snd h)
  | @decrypt k z _ _ ihc ihk =>
    rcases ihc with e | hc
    · subst e; exact hx.elim
    rcases ihk with e | hkey
    · exact absurd ⟨z, by simpa using hc⟩ (hk (invKey k) e.symm)
    · exact Or.inr (analz.decrypt hc hkey)
  | signed _ ih =>
    rcases ih with e | h
    · subst e; exact hx.elim
    · exact Or.inr (analz.signed h)

@[simp] theorem analz_insert_agent (a : Agent) : analz (insert (.agent a) H) = insert (.agent a) (analz H) :=
  analz_insert_atom trivial fun _ e => by cases e
@[simp] theorem analz_insert_nonce (n : Nat) : analz (insert (.nonce n) H) = insert (.nonce n) (analz H) :=
  analz_insert_atom trivial fun _ e => by cases e
@[simp] theorem analz_insert_text (n : Nat) : analz (insert (.text n) H) = insert (.text n) (analz H) :=
  analz_insert_atom trivial fun _ e => by cases e
@[simp] theorem analz_insert_number (n : Nat) :
    analz (insert (.number n) H) = insert (.number n) (analz H) :=
  analz_insert_atom trivial fun _ e => by cases e
@[simp] theorem analz_insert_tag (t : Tag) : analz (insert (.tag t) H) = insert (.tag t) (analz H) :=
  analz_insert_atom trivial fun _ e => by cases e

/-- Inserting a key that opens nothing extractable adds just the key. -/
theorem analz_insert_key {k : Key} (h : k ∉ keysFor (analz H)) :
    analz (insert (.key k) H) = insert (.key k) (analz H) :=
  analz_insert_atom trivial fun _ e => by cases e; exact h

/-- Inserting a pair adds the pair, and what its components give. -/
@[simp] theorem analz_insert_mpair :
    analz (insert ⦃x, y⦄ H) = insert ⦃x, y⦄ (analz (insert x (insert y H))) := by
  apply Subset.antisymm
  · intro z hz
    induction hz with
    | inj h => exact h.elim Or.inl (fun h => Or.inr (analz.inj (Or.inr (Or.inr h))))
    | fst _ ih =>
      rcases ih with e | h
      · cases e; exact Or.inr (analz.inj (Or.inl rfl))
      · exact Or.inr (analz.fst h)
    | snd _ ih =>
      rcases ih with e | h
      · cases e; exact Or.inr (analz.inj (Or.inr (Or.inl rfl)))
      · exact Or.inr (analz.snd h)
    | decrypt _ _ ihc ihk =>
      rcases ihc with e | hc
      · cases e
      rcases ihk with e | hkey
      · cases e
      · exact Or.inr (analz.decrypt hc hkey)
    | signed _ ih =>
      rcases ih with e | h
      · cases e
      · exact Or.inr (analz.signed h)
  · have hp : ⦃x, y⦄ ∈ analz (insert ⦃x, y⦄ H) := analz.inj (mem_insert _ _)
    refine insert_subset_iff.mpr ⟨hp, analz_trans ?_⟩
    exact insert_subset_iff.mpr ⟨analz.fst hp, insert_subset_iff.mpr ⟨analz.snd hp,
      fun _ h => analz.inj (mem_insert_of_mem _ h)⟩⟩

/-- Inserting a signature adds it, and what the signed term gives (signatures hide nothing). -/
@[simp] theorem analz_insert_sign (a : Agent) :
    analz (insert (.sign a x) H) = insert (.sign a x) (analz (insert x H)) := by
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
      rcases ihc with e | hc
      · cases e
      rcases ihk with e | hkey
      · cases e
      · exact Or.inr (analz.decrypt hc hkey)
    | signed _ ih =>
      rcases ih with e | h
      · cases e; exact Or.inr (analz.inj (Or.inl rfl))
      · exact Or.inr (analz.signed h)
  · have hp : Msg.sign a x ∈ analz (insert (.sign a x) H) := analz.inj (mem_insert _ _)
    refine insert_subset_iff.mpr ⟨hp, analz_trans ?_⟩
    exact insert_subset_iff.mpr ⟨analz.signed hp, fun _ h => analz.inj (mem_insert_of_mem _ h)⟩

/-! ## `synth` -/

theorem synth_increasing : H ⊆ synth H := fun _ h => synth.inj h

theorem mem_synth_of_mem (h : x ∈ H) : x ∈ synth H := synth.inj h

theorem synth_mono (h : G ⊆ H) : synth G ⊆ synth H := by
  intro z hz
  induction hz with
  | inj hx => exact synth.inj (h hx)
  | agent a => exact synth.agent a
  | number n => exact synth.number n
  | tag t => exact synth.tag t
  | mpair _ _ ihx ihy => exact synth.mpair ihx ihy
  | crypt _ hk ih => exact synth.crypt ih (h hk)
  | sign _ hk ih => exact synth.sign ih (h hk)

/-- A key can only be had, not built. -/
@[simp] theorem key_mem_synth {k : Key} : Msg.key k ∈ synth H ↔ Msg.key k ∈ H :=
  ⟨fun h => by cases h with | inj h => exact h, synth.inj⟩

/-- A nonce can only be had, not guessed. -/
@[simp] theorem nonce_mem_synth {n : Nat} : Msg.nonce n ∈ synth H ↔ Msg.nonce n ∈ H :=
  ⟨fun h => by cases h with | inj h => exact h, synth.inj⟩

/-- A text can only be had, not guessed. -/
@[simp] theorem text_mem_synth {n : Nat} : Msg.text n ∈ synth H ↔ Msg.text n ∈ H :=
  ⟨fun h => by cases h with | inj h => exact h, synth.inj⟩

theorem mpair_mem_synth : ⦃x, y⦄ ∈ synth H ↔ ⦃x, y⦄ ∈ H ∨ (x ∈ synth H ∧ y ∈ synth H) :=
  ⟨fun h => by cases h with
    | inj h => exact Or.inl h
    | mpair hx hy => exact Or.inr ⟨hx, hy⟩,
   fun h => h.elim synth.inj (fun ⟨hx, hy⟩ => synth.mpair hx hy)⟩

/-- A ciphertext is had, or built with the key. -/
theorem crypt_mem_synth {k : Key} :
    Msg.crypt k x ∈ synth H ↔ Msg.crypt k x ∈ H ∨ (x ∈ synth H ∧ Msg.key k ∈ H) :=
  ⟨fun h => by cases h with
    | inj h => exact Or.inl h
    | crypt hx hk => exact Or.inr ⟨hx, hk⟩,
   fun h => h.elim synth.inj (fun ⟨hx, hk⟩ => synth.crypt hx hk)⟩

/-- A signature is had, or made with the signer's private key. -/
theorem sign_mem_synth {a : Agent} :
    Msg.sign a x ∈ synth H ↔ Msg.sign a x ∈ H ∨ (x ∈ synth H ∧ Msg.key (.priSK a) ∈ H) :=
  ⟨fun h => by cases h with
    | inj h => exact Or.inl h
    | sign hx hk => exact Or.inr ⟨hx, hk⟩,
   fun h => h.elim synth.inj (fun ⟨hx, hk⟩ => synth.sign hx hk)⟩

/-- What can be built from `G` can be built from `H`, if all of `G` can. -/
theorem synth_trans (h : G ⊆ synth H) : synth G ⊆ synth H := by
  intro z hz
  induction hz with
  | inj hx => exact h hx
  | agent a => exact synth.agent a
  | number n => exact synth.number n
  | tag t => exact synth.tag t
  | mpair _ _ ihx ihy => exact synth.mpair ihx ihy
  | crypt _ hk ih => exact synth.crypt ih (key_mem_synth.mp (h hk))
  | sign _ hk ih => exact synth.sign ih (key_mem_synth.mp (h hk))

@[simp] theorem synth_idem : synth (synth H) = synth H :=
  Subset.antisymm (synth_trans (Subset.refl _)) synth_increasing

theorem synth_union_subset : synth G ∪ synth H ⊆ synth (G ∪ H) :=
  union_subset_iff.mpr ⟨synth_mono (subset_union_left _ _), synth_mono (subset_union_right _ _)⟩

/-! ## Examples -/

/-- With the session key, the attacker reads the text inside a ciphertext. -/
example : Msg.text 5 ∈ analz {⦃.agent .spy, .crypt (.sess 1) (.text 5)⦄, .key (.sess 1)} :=
  analz.decrypt (analz.snd (analz.inj (mem_insert _ _))) (analz.inj (Or.inr rfl))

/-- The rewrite rules compute `parts` of a set of terms. -/
example : Msg.nonce 3 ∉ parts (insert ⦃.agent .spy, .text 1⦄ ∅) := by
  simp

/-- Without Alice's signing key, a signature by Alice can only be replayed, not made. -/
example (H : Set Msg) (hk : Msg.key (.priSK (.user 1)) ∉ H) (hs : Msg.sign (.user 1) x ∉ H) :
    Msg.sign (.user 1) x ∉ synth H := by
  rw [sign_mem_synth]
  exact fun h => h.elim hs (fun ⟨_, h⟩ => hk h)

end LeanChat.Model
