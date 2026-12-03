import LeanChat.OpenPGP.Parser
import LeanChat.Util.BigEndian
import LeanChat.Util.Bytes

/-!
# Multiprecision integers and curve OIDs (RFC 9580 §3.2, §9.2)

**MPI:** a two-byte big-endian bit count, then the value in `⌈bits / 8⌉` bytes. The bit count must
describe the value exactly ("starting from its most significant non-zero bit"), so leading zero bytes
are invalid. The parser rejects them, which makes the encoding canonical: each value has exactly one
encoding.

Curve25519 points in OpenPGP are MPIs of `0x40 ‖ 32 bytes`, 263 bits, because the prefix byte `0x40`
has bit 6 as its top set bit. EdDSA signature values are MPIs with their leading zeros stripped, so
they must be left-padded back to 32 bytes when verifying (Stage 8).

**OID:** a one-byte length (1–254), then the DER-encoded object identifier, without its DER tag and
length.

Proved:
* `mpi_encodeMpi`: decoding an encoded MPI gives the value without leading zeros.
* `oid_encodeOid`: decoding an encoded OID gives the OID back.
-/

namespace LeanChat.OpenPGP

open Parser

/-! ## MPI -/

/-- Number of significant bits in a non-zero byte (1–8); 0 for 0. -/
def byteBits (b : UInt8) : Nat :=
  if b.toNat ≥ 128 then 8 else if b.toNat ≥ 64 then 7 else if b.toNat ≥ 32 then 6
  else if b.toNat ≥ 16 then 5 else if b.toNat ≥ 8 then 4 else if b.toNat ≥ 4 then 3
  else if b.toNat ≥ 2 then 2 else if b.toNat ≥ 1 then 1 else 0

theorem byteBits_pos {b : UInt8} (h : b ≠ 0) : 1 ≤ byteBits b ∧ byteBits b ≤ 8 := by
  have hb : b.toNat ≠ 0 := fun e => h (UInt8.toNat_inj.mp (by simpa using e))
  unfold byteBits
  repeat' split
  all_goals omega

/-- Number of significant bits of a big-endian value with no leading zero byte. -/
def bitLength : List UInt8 → Nat
  | [] => 0
  | b :: rest => 8 * rest.length + byteBits b

/-- Read an MPI; returns its value bytes (no leading zeros). -/
def mpi : Parser (List UInt8) := do
  let bits := BigEndian.decodeList (← bytes 2)
  let value ← bytes ((bits + 7) / 8)
  match value with
  | [] => return []
  | b :: rest =>
    if b = 0 then fail "MPI has a leading zero byte"
    if bitLength (b :: rest) ≠ bits then
      fail s!"MPI bit count {bits} does not match its value ({bitLength (b :: rest)} bits)"
    return b :: rest

/-- Remove leading zero bytes. -/
def stripZeros : List UInt8 → List UInt8
  | [] => []
  | b :: rest => if b = 0 then stripZeros rest else b :: rest

theorem stripZeros_head {l : List UInt8} :
    ∀ {b rest}, stripZeros l = b :: rest → b ≠ 0 := by
  induction l with
  | nil => simp [stripZeros]
  | cons x xs ih =>
    intro b rest h
    simp only [stripZeros] at h
    split at h
    · exact ih h
    · rename_i hx; simp only [List.cons.injEq] at h; rw [← h.1]; exact hx

theorem length_stripZeros_le (l : List UInt8) : (stripZeros l).length ≤ l.length := by
  induction l with
  | nil => simp [stripZeros]
  | cons x xs ih => simp only [stripZeros]; split <;> simp <;> omega

/-- Encode a big-endian value as an MPI (leading zeros removed). Requires fewer than 2¹⁶ bits. -/
def encodeMpi (value : List UInt8) : List UInt8 :=
  let v := stripZeros value
  BigEndian.encodeList 2 (bitLength v) ++ v

theorem mpi_encodeMpi (value : List UInt8) (h : (stripZeros value).length < 8192)
    (r : List UInt8) (pos : Nat) :
    (mpi ⟨encodeMpi value ++ r, pos⟩).map (fun x => (x.1, x.2.rest)) = .ok (stripZeros value, r) := by
  unfold encodeMpi
  generalize hv : stripZeros value = v at h ⊢
  have hbits : bitLength v < 2 ^ 16 := by
    cases v with
    | nil => simp [bitLength]
    | cons b rest =>
      have := byteBits_pos (stripZeros_head hv)
      simp only [bitLength, List.length_cons] at h ⊢; omega
  have hl2 := BigEndian.length_encodeList 2 (bitLength v)
  have hd := BigEndian.decodeList_encodeList 2 (bitLength v) (by simpa using hbits)
  have hlen : (bitLength v + 7) / 8 = v.length := by
    cases v with
    | nil => simp [bitLength]
    | cons b rest =>
      have := byteBits_pos (stripZeros_head hv)
      simp only [bitLength, List.length_cons]; omega
  simp only [mpi, List.append_assoc, bind_apply, bytes_append' 2 _ _ _ hl2, hd, hlen, bytes_append]
  cases v with
  | nil => simp [Except.map]
  | cons b rest =>
    have hb := stripZeros_head hv
    simp [hb, Except.map]

/-! ## OID -/

/-- Read a curve OID: length byte (1–254) then the OID bytes. -/
def oid : Parser (List UInt8) := do
  let n ← byte
  if n = 0 ∨ n = 255 then fail s!"invalid OID length {n.toNat} (0 and 255 are reserved)"
  bytes n.toNat

def encodeOid (o : List UInt8) : List UInt8 := UInt8.ofNat o.length :: o

theorem oid_encodeOid (o : List UInt8) (h1 : 1 ≤ o.length) (h2 : o.length < 255)
    (r : List UInt8) (pos : Nat) :
    (oid ⟨encodeOid o ++ r, pos⟩).map (fun x => (x.1, x.2.rest)) = .ok (o, r) := by
  have hn : (UInt8.ofNat o.length).toNat = o.length := Bytes.toNat_ofNat_of_lt (by omega)
  have h0 : ¬ (UInt8.ofNat o.length = 0 ∨ UInt8.ofNat o.length = 255) := by
    intro e
    have hlt : (UInt8.ofNat o.length).toNat ≠ 0 ∧ (UInt8.ofNat o.length).toNat ≠ 255 := by
      rw [hn]; omega
    rcases e with e | e <;> rw [e] at hlt <;> simp at hlt
  simp [oid, encodeOid, h0, hn, bytes_append, Except.map]

/-- The curves we know by name (RFC 9580 §9.2), as OID bytes. -/
def knownCurves : List (String × List UInt8) := [
  ("Ed25519Legacy", [0x2B, 0x06, 0x01, 0x04, 0x01, 0xDA, 0x47, 0x0F, 0x01]),
  ("Curve25519Legacy", [0x2B, 0x06, 0x01, 0x04, 0x01, 0x97, 0x55, 0x01, 0x05, 0x01]),
  ("NIST P-256", [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]),
  ("NIST P-384", [0x2B, 0x81, 0x04, 0x00, 0x22]),
  ("NIST P-521", [0x2B, 0x81, 0x04, 0x00, 0x23]),
  ("brainpoolP256r1", [0x2B, 0x24, 0x03, 0x03, 0x02, 0x08, 0x01, 0x01, 0x07]),
  ("brainpoolP384r1", [0x2B, 0x24, 0x03, 0x03, 0x02, 0x08, 0x01, 0x01, 0x0B]),
  ("brainpoolP512r1", [0x2B, 0x24, 0x03, 0x03, 0x02, 0x08, 0x01, 0x01, 0x0D])
]

def ed25519LegacyOid : List UInt8 := [0x2B, 0x06, 0x01, 0x04, 0x01, 0xDA, 0x47, 0x0F, 0x01]
def curve25519LegacyOid : List UInt8 := [0x2B, 0x06, 0x01, 0x04, 0x01, 0x97, 0x55, 0x01, 0x05, 0x01]

def curveName? (o : List UInt8) : Option String := (knownCurves.find? (·.2 == o)).map (·.1)

/-- Dotted-decimal form of DER OID bytes, e.g. `1.3.6.1.4.1.11591.15.1`. -/
def oidDotted (o : List UInt8) : String :=
  match o with
  | [] => ""
  | first :: rest =>
    let a := min 2 (first.toNat / 40)
    let b := first.toNat - 40 * a
    -- Each later arc is base-128, high bit set on all but its last byte.
    let (arcs, cur) := rest.foldl (init := (#[], 0)) fun (arcs, cur) byte =>
      let cur := cur * 128 + (byte &&& 0x7F).toNat
      if byte &&& 0x80 ≠ 0 then (arcs, cur) else (arcs.push cur, 0)
    let _ := cur
    ".".intercalate ((#[a, b] ++ arcs).toList.map toString)

end LeanChat.OpenPGP
