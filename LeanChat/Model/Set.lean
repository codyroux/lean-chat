/-!
# Sets, for the symbolic model (Stage 23)

The project does not depend on Mathlib, so the model has its own sets: a set is a predicate. The
usual notation (`∈`, `⊆`, `∪`, `insert`, `{x}`, `∅`) comes from the core classes, and the lemmas
here are the few the closure proofs use. Membership unfolds by definition (`Iff.rfl`), so inductive
predicates such as `parts H` can be declared directly with type `Set Msg`.
-/

namespace LeanChat.Model

/-- A set of `α`: a predicate. -/
def Set (α : Type) : Type := α → Prop

namespace Set

variable {α β : Type}

instance : Membership α (Set α) := ⟨fun s a => s a⟩
instance : HasSubset (Set α) := ⟨fun s t => ∀ ⦃a⦄, a ∈ s → a ∈ t⟩
instance : Insert α (Set α) := ⟨fun a s b => b = a ∨ b ∈ s⟩
instance : Singleton α (Set α) := ⟨fun a b => b = a⟩
instance : Union (Set α) := ⟨fun s t a => a ∈ s ∨ a ∈ t⟩
instance : EmptyCollection (Set α) := ⟨fun _ => False⟩

/-- The image of a set under a function. -/
def image (f : α → β) (s : Set α) : Set β := fun b => ∃ a, a ∈ s ∧ f a = b

/-- The set of the elements satisfying `p`. -/
def setOf (p : α → Prop) : Set α := p

theorem ext {s t : Set α} (h : ∀ a, a ∈ s ↔ a ∈ t) : s = t :=
  funext fun a => propext (h a)

@[simp] theorem mem_insert_iff {a b : α} {s : Set α} : a ∈ insert b s ↔ a = b ∨ a ∈ s := Iff.rfl
@[simp] theorem mem_singleton_iff {a b : α} : a ∈ ({b} : Set α) ↔ a = b := Iff.rfl
@[simp] theorem mem_union {a : α} {s t : Set α} : a ∈ s ∪ t ↔ a ∈ s ∨ a ∈ t := Iff.rfl
@[simp] theorem not_mem_empty {a : α} : a ∉ (∅ : Set α) := id
@[simp] theorem mem_image {f : α → β} {s : Set α} {b : β} : b ∈ image f s ↔ ∃ a, a ∈ s ∧ f a = b :=
  Iff.rfl
@[simp] theorem mem_setOf {p : α → Prop} {a : α} : a ∈ setOf p ↔ p a := Iff.rfl

theorem subset_def {s t : Set α} : s ⊆ t ↔ ∀ a, a ∈ s → a ∈ t :=
  ⟨fun h _ ha => h ha, fun h a ha => h a ha⟩

@[simp] theorem Subset.refl (s : Set α) : s ⊆ s := fun _ h => h

theorem Subset.trans {s t u : Set α} (h₁ : s ⊆ t) (h₂ : t ⊆ u) : s ⊆ u := fun _ h => h₂ (h₁ h)

theorem Subset.antisymm {s t : Set α} (h₁ : s ⊆ t) (h₂ : t ⊆ s) : s = t :=
  ext fun _ => ⟨fun h => h₁ h, fun h => h₂ h⟩

theorem mem_of_subset {s t : Set α} {a : α} (h : s ⊆ t) (ha : a ∈ s) : a ∈ t := h ha

@[simp] theorem empty_subset (s : Set α) : ∅ ⊆ s := fun _ h => absurd h not_mem_empty

theorem mem_insert (a : α) (s : Set α) : a ∈ insert a s := Or.inl rfl

theorem mem_insert_of_mem {a : α} (b : α) {s : Set α} (h : a ∈ s) : a ∈ insert b s := Or.inr h

theorem subset_insert (a : α) (s : Set α) : s ⊆ insert a s := fun _ h => Or.inr h

@[simp] theorem insert_subset_iff {a : α} {s t : Set α} : insert a s ⊆ t ↔ a ∈ t ∧ s ⊆ t :=
  ⟨fun h => ⟨h (mem_insert a s), fun _ hb => h (Or.inr hb)⟩,
   fun ⟨ha, hs⟩ _ hb => hb.elim (fun e => e ▸ ha) (fun hb => hs hb)⟩

theorem insert_mono {a : α} {s t : Set α} (h : s ⊆ t) : insert a s ⊆ insert a t :=
  fun _ hb => hb.elim Or.inl (fun hb => Or.inr (h hb))

theorem insert_comm (a b : α) (s : Set α) : insert a (insert b s) = insert b (insert a s) :=
  ext fun _ => by simp only [mem_insert_iff]; exact ⟨fun h => by rcases h with h | h | h <;> simp [h],
                                                      fun h => by rcases h with h | h | h <;> simp [h]⟩

theorem insert_eq_singleton_union (a : α) (s : Set α) : insert a s = {a} ∪ s := rfl

@[simp] theorem singleton_subset_iff {a : α} {s : Set α} : ({a} : Set α) ⊆ s ↔ a ∈ s :=
  ⟨fun h => h rfl, fun h _ hb => (show _ = a from hb) ▸ h⟩

theorem subset_union_left (s t : Set α) : s ⊆ s ∪ t := fun _ h => Or.inl h

theorem subset_union_right (s t : Set α) : t ⊆ s ∪ t := fun _ h => Or.inr h

@[simp] theorem union_subset_iff {s t u : Set α} : s ∪ t ⊆ u ↔ s ⊆ u ∧ t ⊆ u :=
  ⟨fun h => ⟨fun _ ha => h (Or.inl ha), fun _ ha => h (Or.inr ha)⟩,
   fun ⟨hs, ht⟩ _ ha => ha.elim (fun ha => hs ha) (fun ha => ht ha)⟩

theorem union_mono {s s' t t' : Set α} (hs : s ⊆ s') (ht : t ⊆ t') : s ∪ t ⊆ s' ∪ t' :=
  fun _ ha => ha.elim (fun ha => Or.inl (hs ha)) (fun ha => Or.inr (ht ha))

theorem union_comm (s t : Set α) : s ∪ t = t ∪ s :=
  ext fun _ => Or.comm

theorem union_assoc (s t u : Set α) : s ∪ t ∪ u = s ∪ (t ∪ u) :=
  ext fun _ => or_assoc

theorem insert_union (a : α) (s t : Set α) : insert a s ∪ t = insert a (s ∪ t) :=
  ext fun _ => or_assoc

@[simp] theorem empty_union (s : Set α) : ∅ ∪ s = s :=
  ext fun _ => ⟨fun h => h.elim (fun h => absurd h not_mem_empty) id, Or.inr⟩

@[simp] theorem union_empty (s : Set α) : s ∪ ∅ = s :=
  ext fun _ => ⟨fun h => h.elim id (fun h => absurd h not_mem_empty), Or.inl⟩

theorem singleton_eq_insert_empty (a : α) : ({a} : Set α) = insert a ∅ :=
  ext fun _ => ⟨Or.inl, fun h => h.elim id False.elim⟩

@[simp] theorem union_self (s : Set α) : s ∪ s = s :=
  ext fun _ => or_self_iff

theorem union_eq_right {s t : Set α} (h : s ⊆ t) : s ∪ t = t :=
  Subset.antisymm (union_subset_iff.mpr ⟨h, Subset.refl _⟩) (subset_union_right _ _)

theorem union_eq_left {s t : Set α} (h : t ⊆ s) : s ∪ t = s :=
  Subset.antisymm (union_subset_iff.mpr ⟨Subset.refl _, h⟩) (subset_union_left _ _)

theorem image_mono {f : α → β} {s t : Set α} (h : s ⊆ t) : image f s ⊆ image f t :=
  fun _ ⟨a, ha, e⟩ => ⟨a, h ha, e⟩

theorem mem_image_of_mem (f : α → β) {s : Set α} {a : α} (h : a ∈ s) : f a ∈ image f s := ⟨a, h, rfl⟩

end Set

end LeanChat.Model
