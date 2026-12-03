import LeanChat.OpenPGP.Parser
import LeanChat.Util.BigEndian

/-!
# OpenPGP packet framing (RFC 9580 §4.2)

Every OpenPGP object is a sequence of packets, each a header followed by a body. The first header byte
(the "CTB") always has bit 7 set. Bit 6 selects one of two header formats:

* **OpenPGP format** (bit 6 set): tag in bits 5–0. The length is
  - one byte `< 192`;
  - two bytes `192..223, x` for 192–8383;
  - `255` followed by four big-endian bytes;
  - or `224..254`, a *partial* length `2^(b & 31)`. Partial lengths split the body into chunks and are
    allowed only for data packets, and the first chunk must be at least 512 bytes. gpg uses them when
    it streams data of unknown size.
* **Legacy format** (bit 6 clear): tag in bits 5–2. The length type is in bits 1–0: a 1-, 2- or 4-byte
  length, or 3 for "until the end of the input".

The parser reads both formats, because gpg still writes keys in the legacy format. It records what it
saw (`PacketInfo`) so that `lean-chat dev pgp-dump` can show it. The serializer always writes the
OpenPGP format with the shortest length encoding, as RFC 9580 recommends.

Proved:
* `newLength_encodeNewLength`: decoding an encoded length gives the length back.
* `packet_serialize`: parsing a serialized packet gives the packet back.
* `packets_serializeAll`: the same for a whole packet sequence.
-/

namespace LeanChat.OpenPGP

open Parser

/-! ## Packets -/

/-- A packet: its tag and its (reassembled) body. -/
structure Packet where
  tag : Nat
  body : List UInt8
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Packet tags (RFC 9580 §5). -/
def tagName : Nat → String
  | 1 => "Public-Key Encrypted Session Key"
  | 2 => "Signature"
  | 3 => "Symmetric-Key Encrypted Session Key"
  | 4 => "One-Pass Signature"
  | 5 => "Secret-Key"
  | 6 => "Public-Key"
  | 7 => "Secret-Subkey"
  | 8 => "Compressed Data"
  | 9 => "Symmetrically Encrypted Data"
  | 10 => "Marker"
  | 11 => "Literal Data"
  | 12 => "Trust"
  | 13 => "User ID"
  | 14 => "Public-Subkey"
  | 17 => "User Attribute"
  | 18 => "Symmetrically Encrypted and Integrity Protected Data"
  | 19 => "Modification Detection Code"
  | 20 => "AEAD Encrypted Data (LibrePGP)"
  | 21 => "Padding"
  | n => if 60 ≤ n then "Private or Experimental" else "Unknown"

/-- Tags whose bodies may use partial lengths (RFC 9580 §4.2.1.4: data packets only). -/
def partialAllowed (tag : Nat) : Bool := tag ∈ [8, 9, 11, 18, 20]

/-- A packet as found in the input, with header details for display and diagnostics. -/
structure PacketInfo where
  packet : Packet
  offset : Nat
  ctb : UInt8
  /-- `true` for the OpenPGP header format, `false` for legacy. -/
  newFormat : Bool
  /-- Bytes of the first header (CTB plus first length field). -/
  headerLen : Nat
  /-- How the length was encoded. -/
  lengthDesc : String
  /-- Number of body chunks (more than 1 only with partial lengths). -/
  chunks : Nat := 1

/-! ## Lengths in the OpenPGP header format -/

/-- A length field in the OpenPGP format. -/
inductive BodyLength where
  /-- A definite length, and how many bytes encoded it (1, 2 or 5). -/
  | definite (n octets : Nat)
  /-- A partial length: this chunk has `n` bytes, and another length field follows it. -/
  | chunk (n : Nat)
  deriving Repr, BEq, DecidableEq

def newLength : Parser BodyLength := do
  let b0 ← byte
  let n0 := b0.toNat
  if n0 < 192 then return .definite n0 1
  else if n0 < 224 then
    let b1 ← byte
    return .definite ((n0 - 192) * 256 + b1.toNat + 192) 2
  else if n0 = 255 then
    let bs ← bytes 4
    return .definite (BigEndian.decodeList bs) 5
  else return .chunk (2 ^ (n0 - 224))

/-- The shortest OpenPGP-format encoding of a definite length `n < 2^32`. -/
def encodeNewLength (n : Nat) : List UInt8 :=
  if n < 192 then [UInt8.ofNat n]
  else if n < 8384 then [UInt8.ofNat ((n - 192) / 256 + 192), UInt8.ofNat ((n - 192) % 256)]
  else 0xFF :: BigEndian.encodeList 4 n

theorem newLength_encodeNewLength (n : Nat) (h : n < 2 ^ 32) (r : List UInt8) (pos : Nat) :
    newLength ⟨encodeNewLength n ++ r, pos⟩ =
      .ok (.definite n (encodeNewLength n).length, ⟨r, pos + (encodeNewLength n).length⟩) := by
  unfold encodeNewLength
  by_cases h1 : n < 192
  · have hm : n % 256 = n := Nat.mod_eq_of_lt (by omega)
    simp [newLength, h1, hm]
  · by_cases h2 : n < 8384
    · have hm0 : ((n - 192) / 256 + 192) % 256 = (n - 192) / 256 + 192 := Nat.mod_eq_of_lt (by omega)
      have hm1 : (n - 192) % 256 % 256 = (n - 192) % 256 :=
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))
      simp [newLength, h1, h2, hm0, hm1, show ¬ ((n - 192) / 256 + 192 < 192) by omega,
        show (n - 192) / 256 + 192 < 224 by omega]
      omega
    · have hl : (BigEndian.encodeList 4 n).length = 4 := BigEndian.length_encodeList 4 n
      have hd : BigEndian.decodeList (BigEndian.encodeList 4 n) = n :=
        BigEndian.decodeList_encodeList 4 n (by simpa using h)
      simp only [h1, h2, ↓reduceIte, List.cons_append, List.length_cons, hl]
      simp [newLength, bytes_append' 4 _ r _ hl, hd]

/-! ## Packet headers and bodies -/

/-- Collect the chunks of a partial-length body, starting with a chunk of `n` bytes. `fuel` bounds the
    number of chunks (each length field consumes at least one byte, so the input length suffices). -/
def partialChunks : (fuel n : Nat) → (acc : List (List UInt8)) → Parser (List UInt8 × Nat)
  | 0, _, _ => fail "too many partial body chunks"
  | fuel + 1, n, acc => do
    let chunk ← bytes n
    match ← newLength with
    | .chunk m => partialChunks fuel m (chunk :: acc)
    | .definite m _ =>
      let last ← bytes m
      let all := (last :: chunk :: acc).reverse
      return (all.flatten, all.length)

/-- Read one packet. -/
def packet : Parser PacketInfo := do
  let offset ← position
  let ctb ← byte
  if ctb &&& 0x80 = 0 then fail s!"not a packet header: byte {ctb.toNat} has bit 7 clear"
  if ctb &&& 0x40 ≠ 0 then
    -- OpenPGP format.
    let tag := (ctb &&& 0x3F).toNat
    if tag = 0 then fail "packet tag 0 is reserved"
    let len ← newLength
    let headerLen := (← position) - offset
    match len with
    | .definite n octets =>
      let body ← bytes n
      return { packet := ⟨tag, body⟩, offset, ctb, newFormat := true, headerLen,
               lengthDesc := s!"{octets}-octet" }
    | .chunk n =>
      if !partialAllowed tag then
        fail s!"partial body length not allowed for a {tagName tag} packet (tag {tag})"
      if n < 512 then fail s!"first partial body chunk is {n} bytes; at least 512 are required"
      let fuel ← remainingLength
      let (body, chunks) ← partialChunks (fuel + 1) n []
      return { packet := ⟨tag, body⟩, offset, ctb, newFormat := true, headerLen,
               lengthDesc := "partial", chunks }
  else
    -- Legacy format.
    let tag := ((ctb >>> 2) &&& 0x0F).toNat
    if tag = 0 then fail "packet tag 0 is reserved"
    let ltype := (ctb &&& 0x03).toNat
    if ltype = 3 then
      let body ← Parser.rest
      return { packet := ⟨tag, body⟩, offset, ctb, newFormat := false, headerLen := 1,
               lengthDesc := "indeterminate" }
    let octets := if ltype = 0 then 1 else if ltype = 1 then 2 else 4
    let n := BigEndian.decodeList (← bytes octets)
    let body ← bytes n
    return { packet := ⟨tag, body⟩, offset, ctb, newFormat := false, headerLen := 1 + octets,
             lengthDesc := s!"{octets}-octet" }

/-- Read packets until the end of the input. -/
def packetsLoop : (fuel : Nat) → Parser (List PacketInfo)
  | 0 => fail "too many packets"
  | fuel + 1 => do
    if ← atEnd then return []
    let p ← packet
    let ps ← packetsLoop fuel
    return p :: ps

/-- Parse a whole input as a sequence of packets. -/
def parsePackets (input : List UInt8) : Except ParseError (List PacketInfo) :=
  Parser.run (packetsLoop (input.length + 1)) input

/-! ## Serialization (OpenPGP format, shortest lengths) -/

/-- A packet we can serialize: tag 1–63, body shorter than 2³² bytes. -/
def Packet.Valid (p : Packet) : Prop := 1 ≤ p.tag ∧ p.tag < 64 ∧ p.body.length < 2 ^ 32

def serialize (p : Packet) : List UInt8 :=
  UInt8.ofNat (0xC0 + p.tag) :: (encodeNewLength p.body.length ++ p.body)

def serializeAll (ps : List Packet) : List UInt8 := ps.flatMap serialize

/-- The CTB for an OpenPGP-format tag `t < 64` has bits 7 and 6 set, and `t` in the low bits. -/
theorem ctb_fin : ∀ t : Fin 64,
    (UInt8.ofNat (0xC0 + t.val) &&& 0x80 = 0) = False ∧
    (UInt8.ofNat (0xC0 + t.val) &&& 0x40 ≠ 0) = True ∧
    (UInt8.ofNat (0xC0 + t.val) &&& 0x3F).toNat = t.val := by
  decide

theorem packet_serialize (p : Packet) (hv : p.Valid) (r : List UInt8) (pos : Nat) :
    (packet ⟨serialize p ++ r, pos⟩).map (fun x => (x.1.packet, x.2.rest)) = .ok (p, r) := by
  obtain ⟨t1, t64, hlen⟩ := hv
  obtain ⟨h80, h40, hTag⟩ := ctb_fin ⟨p.tag, t64⟩
  have ht0 : ¬ p.tag = 0 := by omega
  simp only [serialize, List.cons_append, packet, bind_apply, position_apply, byte_cons, h80,
    ↓reduceIte, h40, hTag, ht0, List.append_assoc, newLength_encodeNewLength _ hlen,
    bytes_append, pure_apply, Except.map]

theorem packets_serializeAll (ps : List Packet) (hv : ∀ p ∈ ps, p.Valid) :
    ∀ (fuel : Nat) (pos : Nat), ps.length < fuel →
      (packetsLoop fuel ⟨serializeAll ps, pos⟩).map (fun x => (x.1.map (·.packet), x.2.rest)) =
        .ok (ps, []) := by
  induction ps with
  | nil =>
    intro fuel pos hf
    cases fuel with
    | zero => simp at hf
    | succ f => simp [packetsLoop, serializeAll, Except.map]
  | cons p rest ih =>
    intro fuel pos hf
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hp := packet_serialize p (hv p (by simp)) (serializeAll rest) pos
      have hne : (serialize p ++ serializeAll rest).isEmpty = false := by simp [serialize]
      simp only [serializeAll, List.flatMap_cons] at hp hne ⊢
      cases hpk : packet ⟨serialize p ++ List.flatMap serialize rest, pos⟩ with
      | error e => simp [hpk, Except.map] at hp
      | ok res =>
        obtain ⟨info, c⟩ := res
        simp only [hpk, Except.map, Except.ok.injEq, Prod.mk.injEq] at hp
        obtain ⟨hinfo, hc⟩ := hp
        obtain ⟨crest, cpos⟩ := c
        simp only at hc
        subst hc
        have ih' := ih (fun q hq => hv q (by simp [hq])) f cpos (by simp at hf; omega)
        simp only [serializeAll] at ih'
        simp only [packetsLoop, bind_apply, atEnd_apply, hne, Bool.false_eq_true, ↓reduceIte, hpk]
        cases hl : packetsLoop f ⟨List.flatMap serialize rest, cpos⟩ with
        | error e => simp [hl, Except.map] at ih'
        | ok res2 =>
          simp only [hl, Except.map, Except.ok.injEq, Prod.mk.injEq] at ih' ⊢
          simp [hinfo, ih']

/-- Parsing a serialized packet sequence gives it back. -/
theorem parsePackets_serializeAll (ps : List Packet) (hv : ∀ p ∈ ps, p.Valid) :
    (parsePackets (serializeAll ps)).map (·.map (·.packet)) = .ok ps := by
  have hlen : ps.length < (serializeAll ps).length + 1 := by
    have : ∀ qs : List Packet, qs.length ≤ (serializeAll qs).length := by
      intro qs; induction qs with
      | nil => simp
      | cons q qs ih => simp [serializeAll, serialize] at ih ⊢; omega
    have := this ps; omega
  have h := packets_serializeAll ps hv _ 0 hlen
  unfold parsePackets Parser.run
  cases hl : packetsLoop ((serializeAll ps).length + 1) ⟨serializeAll ps, 0⟩ with
  | error e => simp [hl, Except.map] at h
  | ok res =>
    obtain ⟨infos, c⟩ := res
    simp only [hl, Except.map, Except.ok.injEq, Prod.mk.injEq] at h
    simp [h.2, h.1, Except.map]

end LeanChat.OpenPGP
