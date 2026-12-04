/-!
# Byte helpers

Conventions used throughout the project:
* Runtime data is `ByteArray`.
* Specifications and proofs work on `List UInt8`. `Bytes.toList` / `Bytes.ofList` convert between the
  two, and they are inverse to each other (`ofList_toList`, `toList_ofList`). An encoder proved correct
  on lists is therefore correct on `ByteArray` too.
* Text formats (hex, base64, armor) work on `List Char`, and convert to `String` only at the edges.
-/

namespace LeanChat.Bytes

/-- The bytes of a `ByteArray`, as a list. -/
@[inline] def toList (b : ByteArray) : List UInt8 := b.data.toList

/-- A `ByteArray` holding the given bytes. -/
@[inline] def ofList (l : List UInt8) : ByteArray := ⟨l.toArray⟩

@[simp] theorem toList_ofList (l : List UInt8) : toList (ofList l) = l := by
  simp [toList, ofList]

@[simp] theorem ofList_toList (b : ByteArray) : ofList (toList b) = b := by
  cases b; simp [toList, ofList]

theorem size_eq_length (b : ByteArray) : b.size = (toList b).length := by
  cases b; simp [toList, ByteArray.size]

/-- The UTF-8 encoding of a string (for ASCII strings: one byte per character). -/
@[inline] def ofString (s : String) : ByteArray := s.toUTF8

/-- `UInt8.ofNat` then `toNat` is the identity below 256. -/
theorem toNat_ofNat_of_lt {n : Nat} (h : n < 256) : (UInt8.ofNat n).toNat = n :=
  UInt8.toNat_ofNat_of_lt' h

/-! ## XOR -/

/-- Bytewise XOR, truncated to the shorter list. -/
def xorList (a b : List UInt8) : List UInt8 := List.zipWith (· ^^^ ·) a b

@[simp] theorem length_xorList (a b : List UInt8) :
    (xorList a b).length = min a.length b.length := by
  simp [xorList]

theorem UInt8.xor_xor_cancel (x y : UInt8) : x ^^^ y ^^^ y = x := by
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

/-- XOR-ing twice with the same (long enough) key stream gives the input back. -/
theorem xorList_xorList (a b : List UInt8) (h : a.length ≤ b.length) :
    xorList (xorList a b) b = a := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [xorList, List.zipWith_cons_cons] at ih ⊢
      rw [UInt8.xor_xor_cancel, ih ys (by simpa using h)]

/-! ## Constant-time comparison -/

/--
Equality of byte lists that, for lists of equal length, inspects every byte regardless of where the
first difference is: it ORs together the XOR of every pair and tests the result once. Use it for
secret-dependent comparisons (integrity check values, MACs), so the running time does not reveal how
many leading bytes matched. Lengths are not treated as secret.

This is best effort: Lean gives no constant-time guarantee for compiled code. The computation has no
data-dependent branch, and that is what we can control. `ctEqList_iff` proves it is equality.
-/
def ctEqList (a b : List UInt8) : Bool :=
  a.length == b.length && (xorList a b).foldl (· ||| ·) 0 == 0

private theorem foldl_or_eq_zero (l : List UInt8) (acc : UInt8) :
    l.foldl (· ||| ·) acc = 0 ↔ acc = 0 ∧ ∀ x ∈ l, x = 0 := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, UInt8.or_eq_zero_iff, List.mem_cons, forall_eq_or_imp]
    exact and_assoc

private theorem UInt8.xor_eq_zero {x y : UInt8} : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (· ^^^ y) h
    simpa [UInt8.xor_xor_cancel] using this
  · rintro rfl; exact UInt8.xor_self

private theorem xorList_all_zero {a b : List UInt8} (h : a.length = b.length) :
    (∀ x ∈ xorList a b, x = 0) ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [xorList]
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      simp only [xorList, List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp,
        List.cons.injEq] at ih ⊢
      rw [UInt8.xor_eq_zero, ih (by simpa using h)]

/-- `ctEqList` is equality. -/
theorem ctEqList_iff (a b : List UInt8) : ctEqList a b = true ↔ a = b := by
  unfold ctEqList
  by_cases h : a.length = b.length
  · simp only [h, beq_self_eq_true, Bool.true_and, beq_iff_eq, foldl_or_eq_zero, true_and]
    exact xorList_all_zero h
  · simp only [Bool.and_eq_true, beq_iff_eq, h, false_and, false_iff]
    rintro rfl; exact h rfl

theorem ctEqList_self (a : List UInt8) : ctEqList a a = true := (ctEqList_iff a a).2 rfl

/-- Constant-time equality of byte arrays (see `ctEqList`). -/
def ctEq (a b : ByteArray) : Bool := ctEqList (toList a) (toList b)

theorem ctEq_iff (a b : ByteArray) : ctEq a b = true ↔ a = b := by
  rw [ctEq, ctEqList_iff]
  constructor
  · intro h; rw [← ofList_toList a, h, ofList_toList]
  · rintro rfl; rfl

end LeanChat.Bytes

namespace LeanChat

/-- A byte array of exactly `n` bytes (keys, blocks, signatures, digests of known size). -/
abbrev BytesN (n : Nat) := { b : ByteArray // b.size = n }

namespace BytesN

/-- `some` iff `b` has exactly `n` bytes. -/
def ofBytes? {n : Nat} (b : ByteArray) : Option (BytesN n) :=
  if h : b.size = n then some ⟨b, h⟩ else none

theorem ofBytes?_of_size {n : Nat} {b : ByteArray} (h : b.size = n) :
    (ofBytes? b : Option (BytesN n)) = some ⟨b, h⟩ := by
  simp [ofBytes?, h]

theorem ofBytes?_val {n : Nat} (b : BytesN n) : (ofBytes? b.val : Option (BytesN n)) = some b :=
  ofBytes?_of_size b.property

theorem val_of_ofBytes? {n : Nat} {b : ByteArray} {x : BytesN n} (h : ofBytes? b = some x) : x.val = b := by
  unfold ofBytes? at h
  split at h
  · cases h; rfl
  · cases h

/-- `n` zero bytes. -/
def zero (n : Nat) : BytesN n := ⟨⟨Array.replicate n 0⟩, by simp [ByteArray.size]⟩

end BytesN

end LeanChat
