import LeanChat.Util.Bytes

/-!
# Big-endian integers

OpenPGP stores every multi-byte integer big-endian: lengths, timestamps, MPI bit counts, the CRC-24.

The specification works on lists, through little-endian helpers (`encodeLE`/`decodeLE`) because those
recurse on the head of the list, which makes the proofs plain list induction. Big-endian is the reverse.
The integers involved are at most 8 bytes long, so the list overhead doesn't matter.

Proved:
* `decodeList_encodeList`: `decodeList (encodeList w n) = n` whenever `n < 256 ^ w`.
* `encodeList_decodeList`: `encodeList bs.length (decodeList bs) = bs`.

Together these say a `w`-byte field and a number `< 256 ^ w` determine each other exactly.
-/

namespace LeanChat.BigEndian

/-- Little-endian encoding of `n` in exactly `w` bytes (higher bytes are dropped). -/
def encodeLE : (w : Nat) → Nat → List UInt8
  | 0, _ => []
  | w + 1, n => UInt8.ofNat (n % 256) :: encodeLE w (n / 256)

/-- Little-endian decoding. -/
def decodeLE : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * decodeLE rest

/-- Big-endian encoding of `n` in exactly `w` bytes (higher bytes are dropped). -/
def encodeList (w n : Nat) : List UInt8 := (encodeLE w n).reverse

/-- Big-endian decoding. -/
def decodeList (bs : List UInt8) : Nat := decodeLE bs.reverse

theorem length_encodeLE (w n : Nat) : (encodeLE w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [encodeLE, ih]

theorem length_encodeList (w n : Nat) : (encodeList w n).length = w := by
  simp [encodeList, length_encodeLE]

theorem decodeLE_encodeLE (w n : Nat) (h : n < 256 ^ w) : decodeLE (encodeLE w n) = n := by
  induction w generalizing n with
  | zero => simp at h; simp [encodeLE, decodeLE, h]
  | succ w ih =>
    have h' : n / 256 < 256 ^ w := by
      rw [Nat.pow_succ] at h
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at h)
    simp only [encodeLE, decodeLE, ih _ h', UInt8.toNat_ofNat']
    omega

theorem encodeLE_decodeLE (bs : List UInt8) : encodeLE bs.length (decodeLE bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    have hb := UInt8.toNat_lt b
    have h1 : (b.toNat + 256 * decodeLE rest) % 256 = b.toNat := by omega
    have h2 : (b.toNat + 256 * decodeLE rest) / 256 = decodeLE rest := by omega
    simp only [List.length_cons, encodeLE, decodeLE, h1, h2, ih, UInt8.ofNat_toNat]

theorem decodeList_encodeList (w n : Nat) (h : n < 256 ^ w) : decodeList (encodeList w n) = n := by
  simp [decodeList, encodeList, decodeLE_encodeLE w n h]

theorem encodeList_decodeList (bs : List UInt8) : encodeList bs.length (decodeList bs) = bs := by
  have := encodeLE_decodeLE bs.reverse
  simp only [List.length_reverse] at this
  simp [encodeList, decodeList, this]

/-- Big-endian encoding of `n` in exactly `w` bytes. -/
def encode (w n : Nat) : ByteArray := Bytes.ofList (encodeList w n)

/-- Big-endian decoding of a whole byte array. -/
def decode (b : ByteArray) : Nat := decodeList (Bytes.toList b)

theorem decode_encode (w n : Nat) (h : n < 256 ^ w) : decode (encode w n) = n := by
  simp [decode, encode, decodeList_encodeList w n h]

/-- Read the `w`-byte big-endian integer at `pos`, if the array is long enough. -/
def read? (b : ByteArray) (pos w : Nat) : Option Nat :=
  if pos + w ≤ b.size then some (decode (b.extract pos (pos + w))) else none

def u16 (n : UInt16) : ByteArray := encode 2 n.toNat
def u32 (n : UInt32) : ByteArray := encode 4 n.toNat
def u64 (n : UInt64) : ByteArray := encode 8 n.toNat

end LeanChat.BigEndian
