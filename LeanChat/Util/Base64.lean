import LeanChat.Util.Bytes

/-!
# Base64 (RFC 4648 §4)

The standard alphabet `A–Z a–z 0–9 + /`, with `=` padding.

Decoding is strict:
* the input length must be a multiple of 4;
* padding is allowed only at the very end;
* there are no line breaks or whitespace (the armor layer strips them before decoding);
* the unused bits before the padding must be zero (RFC 4648 §3.5), so each byte string has exactly one
  accepted encoding.

Proved: `decode (encode b) = some b`.

Each 3-byte group is treated as a 24-bit number `n = a·2¹⁶ + b·2⁸ + c`, whose four 6-bit digits are
`n / 2¹⁸`, `n / 2¹² % 64`, `n / 2⁶ % 64` and `n % 64`. Writing it with `/` and `%` by constants (rather
than shifts and masks) lets `omega` discharge all the arithmetic in the proof.
-/

namespace LeanChat.Base64

/-- The character for a 6-bit value. -/
def sextetChar (v : Nat) : Char :=
  if v < 26 then Char.ofNat (v + 65)        -- 'A'..'Z'
  else if v < 52 then Char.ofNat (v + 71)   -- 'a'..'z'
  else if v < 62 then Char.ofNat (v - 4)    -- '0'..'9'
  else if v = 62 then '+'
  else '/'

/-- The 6-bit value of a base64 character (not padding). -/
def charSextet (c : Char) : Option Nat :=
  let n := c.toNat
  if 65 ≤ n && n ≤ 90 then some (n - 65)
  else if 97 ≤ n && n ≤ 122 then some (n - 71)
  else if 48 ≤ n && n ≤ 57 then some (n + 4)
  else if n == 43 then some 62
  else if n == 47 then some 63
  else none

/-- The padding character. -/
def pad : Char := '='

theorem charSextet_sextetChar_fin : ∀ v : Fin 64, charSextet (sextetChar v) = some v := by
  decide

theorem sextetChar_ne_pad_fin : ∀ v : Fin 64, sextetChar v ≠ pad := by
  decide

theorem charSextet_sextetChar {v : Nat} (h : v < 64) : charSextet (sextetChar v) = some v :=
  charSextet_sextetChar_fin ⟨v, h⟩

theorem sextetChar_ne_pad {v : Nat} (h : v < 64) : sextetChar v ≠ pad :=
  sextetChar_ne_pad_fin ⟨v, h⟩

/-! ## Encoding -/

def encodeList : List UInt8 → List Char
  | [] => []
  | [a] =>
    let n := a.toNat * 65536
    [sextetChar (n / 262144), sextetChar (n / 4096 % 64), pad, pad]
  | [a, b] =>
    let n := a.toNat * 65536 + b.toNat * 256
    [sextetChar (n / 262144), sextetChar (n / 4096 % 64), sextetChar (n / 64 % 64), pad]
  | a :: b :: c :: rest =>
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    sextetChar (n / 262144) :: sextetChar (n / 4096 % 64) :: sextetChar (n / 64 % 64) ::
      sextetChar (n % 64) :: encodeList rest

/-! ## Decoding -/

/-- The three bytes of a 24-bit group. -/
def groupBytes (n : Nat) : List UInt8 :=
  [UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256 % 256), UInt8.ofNat (n % 256)]

/-- Decode an unpadded quad. -/
def decodeFull (c0 c1 c2 c3 : Char) : Option (List UInt8) := do
  let s0 ← charSextet c0
  let s1 ← charSextet c1
  let s2 ← charSextet c2
  let s3 ← charSextet c3
  some (groupBytes (s0 * 262144 + s1 * 4096 + s2 * 64 + s3))

/-- Decode the final quad, which may end in one or two `=`. Non-zero leftover bits are rejected. -/
def decodeLast (c0 c1 c2 c3 : Char) : Option (List UInt8) := do
  if c3 = pad then
    let s0 ← charSextet c0
    let s1 ← charSextet c1
    if c2 = pad then
      let n := s0 * 262144 + s1 * 4096
      if n % 65536 = 0 then some [UInt8.ofNat (n / 65536)] else none
    else
      let s2 ← charSextet c2
      let n := s0 * 262144 + s1 * 4096 + s2 * 64
      if n % 256 = 0 then some [UInt8.ofNat (n / 65536), UInt8.ofNat (n / 256 % 256)] else none
  else
    decodeFull c0 c1 c2 c3

def decodeList : List Char → Option (List UInt8)
  | c0 :: c1 :: c2 :: c3 :: rest =>
    if rest.isEmpty then decodeLast c0 c1 c2 c3
    else do
      let g ← decodeFull c0 c1 c2 c3
      let r ← decodeList rest
      some (g ++ r)
  | [] => some []
  | _ => none

/-! ## Correctness -/

/-- A full group's four digits decode back to its three bytes. -/
theorem decodeFull_group (a b c : UInt8) :
    let n := a.toNat * 65536 + b.toNat * 256 + c.toNat
    decodeFull (sextetChar (n / 262144)) (sextetChar (n / 4096 % 64)) (sextetChar (n / 64 % 64))
      (sextetChar (n % 64)) = some [a, b, c] := by
  intro n
  have ha := UInt8.toNat_lt a
  have hb := UInt8.toNat_lt b
  have hc := UInt8.toNat_lt c
  have h0 : n / 262144 < 64 := by omega
  have h1 : n / 4096 % 64 < 64 := Nat.mod_lt _ (by decide)
  have h2 : n / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
  have h3 : n % 64 < 64 := Nat.mod_lt _ (by decide)
  have e : n / 262144 * 262144 + n / 4096 % 64 * 4096 + n / 64 % 64 * 64 + n % 64 = n := by omega
  have ea : n / 65536 = a.toNat := by omega
  have eb : n / 256 % 256 = b.toNat := by omega
  have ec : n % 256 = c.toNat := by omega
  simp only [decodeFull, charSextet_sextetChar h0, charSextet_sextetChar h1,
    charSextet_sextetChar h2, charSextet_sextetChar h3, Option.bind_eq_bind, Option.bind_some, e,
    groupBytes, ea, eb, ec, UInt8.ofNat_toNat]

theorem decodeList_encodeList (l : List UInt8) : decodeList (encodeList l) = some l := by
  match l with
  | [] => rfl
  | [a] =>
    have ha := UInt8.toNat_lt a
    have h0 : a.toNat * 65536 / 262144 < 64 := by omega
    have h1 : a.toNat * 65536 / 4096 % 64 < 64 := Nat.mod_lt _ (by decide)
    have e1 : (a.toNat * 65536 / 262144 * 262144 + a.toNat * 65536 / 4096 % 64 * 4096) % 65536 = 0 := by
      omega
    have e2 : (a.toNat * 65536 / 262144 * 262144 + a.toNat * 65536 / 4096 % 64 * 4096) / 65536
        = a.toNat := by omega
    simp [encodeList, decodeList, decodeLast, charSextet_sextetChar h0, charSextet_sextetChar h1, e1, e2]
  | [a, b] =>
    have ha := UInt8.toNat_lt a
    have hb := UInt8.toNat_lt b
    have h0 : (a.toNat * 65536 + b.toNat * 256) / 262144 < 64 := by omega
    have h1 : (a.toNat * 65536 + b.toNat * 256) / 4096 % 64 < 64 := Nat.mod_lt _ (by decide)
    have h2 : (a.toNat * 65536 + b.toNat * 256) / 64 % 64 < 64 := Nat.mod_lt _ (by decide)
    have hne := sextetChar_ne_pad h2
    have e1 : ((a.toNat * 65536 + b.toNat * 256) / 262144 * 262144
        + (a.toNat * 65536 + b.toNat * 256) / 4096 % 64 * 4096
        + (a.toNat * 65536 + b.toNat * 256) / 64 % 64 * 64) % 256 = 0 := by omega
    have e2 : ((a.toNat * 65536 + b.toNat * 256) / 262144 * 262144
        + (a.toNat * 65536 + b.toNat * 256) / 4096 % 64 * 4096
        + (a.toNat * 65536 + b.toNat * 256) / 64 % 64 * 64) / 65536 = a.toNat := by omega
    have e3 : ((a.toNat * 65536 + b.toNat * 256) / 262144 * 262144
        + (a.toNat * 65536 + b.toNat * 256) / 4096 % 64 * 4096
        + (a.toNat * 65536 + b.toNat * 256) / 64 % 64 * 64) / 256 % 256 = b.toNat := by omega
    simp [encodeList, decodeList, decodeLast, charSextet_sextetChar h0, charSextet_sextetChar h1,
      charSextet_sextetChar h2, hne, e1, e2, e3]
  | a :: b :: c :: rest =>
    have hc := UInt8.toNat_lt c
    have hb := UInt8.toNat_lt b
    have ha := UInt8.toNat_lt a
    have h3 : (a.toNat * 65536 + b.toNat * 256 + c.toNat) % 64 < 64 := Nat.mod_lt _ (by decide)
    have hne := sextetChar_ne_pad h3
    have hg := decodeFull_group a b c
    simp only at hg
    have ih := decodeList_encodeList rest
    cases hrest : encodeList rest with
    | nil =>
      have : rest = [] := by
        match rest, hrest with
        | [], _ => rfl
        | [_], h => simp [encodeList] at h
        | [_, _], h => simp [encodeList] at h
        | _ :: _ :: _ :: _, h => simp [encodeList] at h
      subst this
      simp [encodeList, decodeList, decodeLast, hne, hg]
    | cons x xs =>
      rw [hrest] at ih
      simp [encodeList, decodeList, hrest, hg, ih]

/-- Base64 encoding. -/
def encode (b : ByteArray) : String := String.ofList (encodeList (Bytes.toList b))

/-- Strict base64 decoding. -/
def decode (s : String) : Option ByteArray := (decodeList s.toList).map Bytes.ofList

theorem decode_encode (b : ByteArray) : decode (encode b) = some b := by
  simp [decode, encode, String.toList_ofList, decodeList_encodeList]

end LeanChat.Base64
