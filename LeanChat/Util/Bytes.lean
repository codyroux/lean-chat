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

/--
Equality of byte arrays that, for arrays of equal length, inspects every byte regardless of where the
first difference is. Use it to compare secret-dependent values (MACs, checksums, key-wrap integrity
values) so the running time doesn't reveal the position of the first mismatch. Lengths are not secret.

This is best effort: Lean gives no constant-time guarantee for compiled code. The loop has no
data-dependent branch, and that is what we can control.
-/
def ctEq (a b : ByteArray) : Bool := Id.run do
  if a.size != b.size then return false
  let mut acc : UInt8 := 0
  for h : i in [0:a.size] do
    acc := acc ||| (a[i]'h.upper ^^^ b[i]!)
  return acc == 0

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

/-- `n` zero bytes. -/
def zero (n : Nat) : BytesN n := ⟨⟨Array.replicate n 0⟩, by simp [ByteArray.size]⟩

end BytesN

end LeanChat
