import LeanChat.Util.Bytes

/-!
# Hexadecimal (RFC 4648 §8, "base16")

Encoding produces lowercase. Decoding accepts both cases and rejects odd lengths and non-hex
characters. `decodeLoose` also skips whitespace; it is meant for test vectors written across lines.

Proved: `decode (encode b) = some b`.
-/

namespace LeanChat.Hex

/-- The lowercase hex digit for a 4-bit value. -/
def nibbleChar (v : Nat) : Char :=
  if v < 10 then Char.ofNat (v + 48) else Char.ofNat (v + 87)

/-- The value of a hex digit (either case). -/
def charNibble (c : Char) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n && n ≤ 57 then some (n - 48)
  else if 97 ≤ n && n ≤ 102 then some (n - 87)
  else if 65 ≤ n && n ≤ 70 then some (n - 55)
  else none

theorem charNibble_nibbleChar_fin : ∀ v : Fin 16, charNibble (nibbleChar v) = some v := by
  decide

theorem charNibble_nibbleChar {v : Nat} (h : v < 16) : charNibble (nibbleChar v) = some v :=
  charNibble_nibbleChar_fin ⟨v, h⟩

def encodeList : List UInt8 → List Char
  | [] => []
  | b :: rest => nibbleChar (b.toNat / 16) :: nibbleChar (b.toNat % 16) :: encodeList rest

def decodeList : List Char → Option (List UInt8)
  | [] => some []
  | [_] => none
  | hi :: lo :: rest => do
    let x ← charNibble hi
    let y ← charNibble lo
    let r ← decodeList rest
    some (UInt8.ofNat (x * 16 + y) :: r)

theorem decodeList_encodeList (l : List UInt8) : decodeList (encodeList l) = some l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    have hb := UInt8.toNat_lt b
    have h1 : b.toNat / 16 < 16 := by omega
    have h2 : b.toNat % 16 < 16 := by omega
    have h3 : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
    simp only [encodeList, decodeList, charNibble_nibbleChar h1, charNibble_nibbleChar h2, ih,
      Option.bind_eq_bind, Option.bind_some, h3, UInt8.ofNat_toNat]

/-- Lowercase hex encoding. -/
def encode (b : ByteArray) : String := String.ofList (encodeList (Bytes.toList b))

/-- Strict hex decoding (either case, even length, no other characters). -/
def decode (s : String) : Option ByteArray := (decodeList s.toList).map Bytes.ofList

theorem decode_encode (b : ByteArray) : decode (encode b) = some b := by
  simp [decode, encode, String.toList_ofList, decodeList_encodeList]

/-- Hex decoding that skips whitespace. For test vectors written across lines. -/
def decodeLoose (s : String) : Option ByteArray :=
  (decodeList (s.toList.filter (!·.isWhitespace))).map Bytes.ofList

/-- `decodeLoose`, panicking on malformed input. For literals in tests only. -/
def decode! (s : String) : ByteArray :=
  match decodeLoose s with
  | some b => b
  | none => panic! s!"Hex.decode!: malformed hex literal"

end LeanChat.Hex
