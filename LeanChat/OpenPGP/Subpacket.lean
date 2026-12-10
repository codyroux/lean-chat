import LeanChat.OpenPGP.Parser
import LeanChat.Util.BigEndian
import LeanChat.Util.Bytes

/-!
# Signature subpackets (RFC 9580 §5.2.3.7)

A subpacket area is a sequence of subpackets, each made of:
* a length: 1 byte (`< 192`), 2 bytes (first byte 192–254), or `0xFF` then 4 bytes;
* a type byte, whose bit 7 is the *critical* flag;
* the data. The length counts the type byte plus the data.

Subpackets are kept raw (`RawSubpacket`). The accessors and constructors below read and build the
types lean-chat uses. Encoding always uses the shortest length form; `Signature.parseSignature` rejects
any other form, so a parsed signature re-encodes to exactly its input.

Proved:
* `subLength_encodeSubLength`: decoding an encoded length gives the length back.
* `parseSubpackets_encodeSubpackets`: parsing an encoded area gives its subpackets back.
-/

namespace LeanChat.OpenPGP

open Parser

/-- One subpacket, as it appears in an area. -/
structure RawSubpacket where
  critical : Bool
  /-- 0–127; bit 7 of the type byte is `critical`. -/
  type : UInt8
  data : List UInt8
  deriving Repr, DecidableEq, BEq, Inhabited

/-! ## Lengths -/

def subLength : Parser Nat := do
  let b0 ← byte
  let n0 := b0.toNat
  if n0 < 192 then return n0
  else if n0 < 255 then
    let b1 ← byte
    return (n0 - 192) * 256 + b1.toNat + 192
  else return BigEndian.decodeList (← bytes 4)

/-- The shortest encoding of a subpacket length `n < 2^32`. -/
def encodeSubLength (n : Nat) : List UInt8 :=
  if n < 192 then [UInt8.ofNat n]
  else if n < 16320 then [UInt8.ofNat ((n - 192) / 256 + 192), UInt8.ofNat ((n - 192) % 256)]
  else 0xFF :: BigEndian.encodeList 4 n

theorem subLength_encodeSubLength (n : Nat) (h : n < 2 ^ 32) (r : List UInt8) (pos : Nat) :
    subLength ⟨encodeSubLength n ++ r, pos⟩ = .ok (n, ⟨r, pos + (encodeSubLength n).length⟩) := by
  unfold encodeSubLength
  by_cases h1 : n < 192
  · have hm : n % 256 = n := Nat.mod_eq_of_lt (by omega)
    simp [subLength, h1, hm]
  · by_cases h2 : n < 16320
    · have hm0 : ((n - 192) / 256 + 192) % 256 = (n - 192) / 256 + 192 := Nat.mod_eq_of_lt (by omega)
      have hm1 : (n - 192) % 256 % 256 = (n - 192) % 256 :=
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      simp [subLength, h1, h2, hm0, hm1, show ¬ ((n - 192) / 256 + 192 < 192) by omega,
        show (n - 192) / 256 + 192 < 255 by omega]
      omega
    · have hl : (BigEndian.encodeList 4 n).length = 4 := BigEndian.length_encodeList 4 n
      have hd : BigEndian.decodeList (BigEndian.encodeList 4 n) = n :=
        BigEndian.decodeList_encodeList 4 n (by simpa using h)
      simp only [h1, h2, ↓reduceIte, List.cons_append, List.length_cons, hl]
      simp [subLength, bytes_append' 4 _ r _ hl, hd]

/-! ## Subpackets and areas -/

def subpacket : Parser RawSubpacket := do
  let n ← subLength
  if n = 0 then fail "subpacket length 0"
  let t ← byte
  let data ← bytes (n - 1)
  return ⟨t &&& 0x80 != 0, t &&& 0x7F, data⟩

def RawSubpacket.typeByte (sp : RawSubpacket) : UInt8 :=
  if sp.critical then sp.type ||| 0x80 else sp.type

def encodeSubpacket (sp : RawSubpacket) : List UInt8 :=
  encodeSubLength (sp.data.length + 1) ++ sp.typeByte :: sp.data

def RawSubpacket.Valid (sp : RawSubpacket) : Prop := sp.type.toNat < 128 ∧ sp.data.length + 1 < 2 ^ 32

theorem typeByte_fin : ∀ t : Fin 128,
    ((UInt8.ofNat t.val ||| 0x80) &&& 0x80 != 0) = true ∧
    ((UInt8.ofNat t.val ||| 0x80) &&& 0x7F) = UInt8.ofNat t.val ∧
    (UInt8.ofNat t.val &&& 0x80 != 0) = false ∧
    (UInt8.ofNat t.val &&& 0x7F) = UInt8.ofNat t.val := by
  decide

theorem typeByte_decode (sp : RawSubpacket) (h : sp.type.toNat < 128) :
    (sp.typeByte &&& 0x80 != 0) = sp.critical ∧ sp.typeByte &&& 0x7F = sp.type := by
  have e : UInt8.ofNat sp.type.toNat = sp.type := UInt8.ofNat_toNat
  obtain ⟨h1, h2, h3, h4⟩ := typeByte_fin ⟨sp.type.toNat, h⟩
  simp only [e] at h1 h2 h3 h4
  unfold RawSubpacket.typeByte
  cases sp.critical <;> simp [h1, h2, h3, h4]

theorem subpacket_encodeSubpacket (sp : RawSubpacket) (hv : sp.Valid) (r : List UInt8) (pos : Nat) :
    ∃ pos', subpacket ⟨encodeSubpacket sp ++ r, pos⟩ = .ok (sp, ⟨r, pos'⟩) := by
  obtain ⟨ht, hl⟩ := hv
  obtain ⟨hc, hty⟩ := typeByte_decode sp ht
  refine ⟨pos + (encodeSubLength (sp.data.length + 1)).length + 1 + sp.data.length, ?_⟩
  cases sp
  simp only at hc hty hl
  simp only [subpacket, encodeSubpacket, List.append_assoc, List.cons_append, bind_apply,
    subLength_encodeSubLength _ hl, Nat.add_one_ne_zero, ↓reduceIte, byte_cons,
    Nat.add_sub_cancel, bytes_append, pure_apply, hc, hty]

/-- Read subpackets until the end of the input. -/
def subpacketsLoop : (fuel : Nat) → Parser (List RawSubpacket)
  | 0 => fail "too many subpackets"
  | fuel + 1 => do
    if ← atEnd then return []
    let s ← subpacket
    let ss ← subpacketsLoop fuel
    return s :: ss

/-- Parse a whole subpacket area. -/
def parseSubpackets (area : List UInt8) : Except ParseError (List RawSubpacket) :=
  Parser.run (subpacketsLoop (area.length + 1)) area

def encodeSubpackets (l : List RawSubpacket) : List UInt8 := l.flatMap encodeSubpacket

theorem subpacketsLoop_encode (l : List RawSubpacket) (hv : ∀ sp ∈ l, sp.Valid) :
    ∀ (fuel pos : Nat), l.length < fuel →
      ∃ pos', subpacketsLoop fuel ⟨encodeSubpackets l, pos⟩ = .ok (l, ⟨[], pos'⟩) := by
  induction l with
  | nil =>
    intro fuel pos hf
    cases fuel with
    | zero => simp at hf
    | succ f => exact ⟨pos, by simp [subpacketsLoop, encodeSubpackets]⟩
  | cons sp rest ih =>
    intro fuel pos hf
    cases fuel with
    | zero => simp at hf
    | succ f =>
      obtain ⟨p1, h1⟩ := subpacket_encodeSubpacket sp (hv sp (by simp)) (encodeSubpackets rest) pos
      obtain ⟨p2, h2⟩ := ih (fun q hq => hv q (by simp [hq])) f p1 (by simp at hf; omega)
      have hne : (encodeSubpacket sp ++ encodeSubpackets rest).isEmpty = false := by
        simp [encodeSubpacket]
      refine ⟨p2, ?_⟩
      simp only [encodeSubpackets, List.flatMap_cons] at h1 h2 hne ⊢
      simp only [subpacketsLoop, bind_apply, atEnd_apply, hne, Bool.false_eq_true, ↓reduceIte, h1, h2,
        pure_apply]

theorem length_le_encodeSubpackets (l : List RawSubpacket) : l.length ≤ (encodeSubpackets l).length := by
  induction l with
  | nil => simp
  | cons sp rest ih => simp [encodeSubpackets, encodeSubpacket] at ih ⊢; omega

/-- Parsing an encoded area gives its subpackets back. -/
theorem parseSubpackets_encodeSubpackets (l : List RawSubpacket) (hv : ∀ sp ∈ l, sp.Valid) :
    parseSubpackets (encodeSubpackets l) = .ok l := by
  obtain ⟨p, h⟩ := subpacketsLoop_encode l hv _ 0
    (Nat.lt_succ_of_le (length_le_encodeSubpackets l))
  simp [parseSubpackets, Parser.run, h]

/-! ## Types lean-chat reads and writes -/

namespace Subpacket

def creationTimeType : UInt8 := 2
def sigExpirationType : UInt8 := 3
def keyExpirationType : UInt8 := 9
def prefSymmetricType : UInt8 := 11
def issuerKeyIdType : UInt8 := 16
def notationType : UInt8 := 20
def prefHashType : UInt8 := 21
def prefCompressionType : UInt8 := 22
def keyServerPrefsType : UInt8 := 23
def keyFlagsType : UInt8 := 27
def reasonForRevocationType : UInt8 := 29
def featuresType : UInt8 := 30
def issuerFingerprintType : UInt8 := 33

/-- The types whose meaning we know; a critical subpacket of any other type invalidates a signature. -/
def knownTypes : List UInt8 := [2, 3, 9, 11, 16, 20, 21, 22, 23, 27, 29, 30, 33]

/-- The data of the first subpacket of a type. -/
def find? (l : List RawSubpacket) (type : UInt8) : Option (List UInt8) :=
  (l.find? (·.type == type)).map (·.data)

def creationTime (t : Nat) : RawSubpacket := ⟨false, creationTimeType, BigEndian.encodeList 4 t⟩
def issuerFingerprint (fpr : List UInt8) : RawSubpacket := ⟨false, issuerFingerprintType, 4 :: fpr⟩
def issuerKeyId (id : List UInt8) : RawSubpacket := ⟨false, issuerKeyIdType, id⟩
def keyFlags (flags : UInt8) : RawSubpacket := ⟨false, keyFlagsType, [flags]⟩
def sigExpiration (seconds : Nat) : RawSubpacket := ⟨false, sigExpirationType, BigEndian.encodeList 4 seconds⟩
def keyExpiration (seconds : Nat) : RawSubpacket := ⟨false, keyExpirationType, BigEndian.encodeList 4 seconds⟩
def prefSymmetric (algos : List UInt8) : RawSubpacket := ⟨false, prefSymmetricType, algos⟩
def prefHash (algos : List UInt8) : RawSubpacket := ⟨false, prefHashType, algos⟩
def prefCompression (algos : List UInt8) : RawSubpacket := ⟨false, prefCompressionType, algos⟩
def features (flags : UInt8) : RawSubpacket := ⟨false, featuresType, [flags]⟩
/-- Reason for revocation (RFC 9580 §5.2.3.31): a code, then a UTF-8 description. -/
def reasonForRevocation (code : UInt8) (text : List UInt8) : RawSubpacket :=
  ⟨false, reasonForRevocationType, code :: text⟩

/-- Features (RFC 9580 §5.2.3.32): bit 0, version 1 SEIPD (with MDC). -/
def featureSeipdV1 : UInt8 := 0x01

/-- Key flags (RFC 9580 §5.2.3.29), first byte. -/
def flagCertify : UInt8 := 0x01
def flagSign : UInt8 := 0x02
def flagEncryptComms : UInt8 := 0x04
def flagEncryptStorage : UInt8 := 0x08
def flagAuthenticate : UInt8 := 0x20

/-- A four-byte big-endian time field. -/
def time? (data : List UInt8) : Option Nat :=
  if data.length = 4 then some (BigEndian.decodeList data) else none

end Subpacket

/-! ## Notations (RFC 9580 §5.2.3.24) -/

/-- A notation: name and value, and whether the value is human-readable text. -/
structure Notation where
  humanReadable : Bool
  name : List UInt8
  value : List UInt8
  deriving Repr, DecidableEq, BEq

/-- Notation data: 4 flag bytes (bit 7 of the first: human-readable), name length (2), value length
    (2), name, value. -/
def Notation.encode (n : Notation) : List UInt8 :=
  [if n.humanReadable then 0x80 else 0, 0, 0, 0] ++ BigEndian.encodeList 2 n.name.length ++
    BigEndian.encodeList 2 n.value.length ++ n.name ++ n.value

def Notation.decode? (data : List UInt8) : Option Notation :=
  match data with
  | f0 :: _ :: _ :: _ :: n1 :: n2 :: v1 :: v2 :: rest =>
    let nl := BigEndian.decodeList [n1, n2]
    let vl := BigEndian.decodeList [v1, v2]
    if rest.length = nl + vl then
      some ⟨f0 &&& 0x80 != 0, rest.take nl, rest.drop nl⟩
    else none
  | _ => none

def Notation.subpacket (n : Notation) (critical : Bool := false) : RawSubpacket :=
  ⟨critical, Subpacket.notationType, n.encode⟩

/-- The lean-chat tag (`docs/PLAN.md` §2.2): notation `protocol@lean-chat` = `v1`. -/
def chatTag : Notation :=
  ⟨true, Bytes.toList (Bytes.ofString "protocol@lean-chat"), Bytes.toList (Bytes.ofString "v1")⟩

/-- The lean-chat rotation tag (`docs/PLAN.md` §10.4, D19): notation `rotation@lean-chat` = `v1`.
    A signature carrying it names its key's successor; it is a third signing context, apart from
    chat messages and from what keys sign elsewhere. -/
def rotationTag : Notation :=
  ⟨true, Bytes.toList (Bytes.ofString "rotation@lean-chat"), Bytes.toList (Bytes.ofString "v1")⟩

/-- The lean-chat access tag (Stage 49, D30): notation `access@lean-chat` = `v1`. A signature carrying
    it lets the key's owner read or empty its mailbox on a server, once; it is a fourth signing
    context, never a chat message or a rotation notice. -/
def accessTag : Notation :=
  ⟨true, Bytes.toList (Bytes.ofString "access@lean-chat"), Bytes.toList (Bytes.ofString "v1")⟩

/-- The notations in an area. Malformed notation data is skipped here; a signature carrying it is
    still rejected if it is critical. -/
def notations (l : List RawSubpacket) : List Notation :=
  l.filterMap fun sp => if sp.type = Subpacket.notationType then Notation.decode? sp.data else none

end LeanChat.OpenPGP
