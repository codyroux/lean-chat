import LeanChat.OpenPGP.Packet
import LeanChat.OpenPGP.Mpi
import LeanChat.Crypto.Hash
import LeanChat.Util.Hex

/-!
# Version 4 public keys and fingerprints (RFC 9580 §5.5.2, §5.5.5, §5.5.4)

The body of a Public-Key (tag 6) or Public-Subkey (tag 14) packet in our profile (`docs/PLAN.md`, D1):

```
04                       version 4
TT TT TT TT              creation time, seconds since 1970 (big-endian)
16 | 12                  algorithm: 22 EdDSALegacy | 18 ECDH
OID                      Ed25519Legacy | Curve25519Legacy (length byte, then the DER OID body)
MPI(40 ‖ 32 bytes)       the public point, 263 bits
03 01 HH CC              ECDH only: KDF parameters (hash HH, key-wrap cipher CC)
```

Any other version, algorithm, curve, point shape or KDF choice is rejected. Keys outside the profile
can still be listed (`pgp-dump`) and fingerprinted from their raw body (`fingerprintOfBody`), but they
cannot become `PublicKey`s.

**Fingerprints:** the v4 fingerprint is `SHA-1(0x99 ‖ body length as 2 bytes ‖ body)`, and the key ID
is its last 8 bytes. They are computed for display and gpg compatibility only. lean-chat identifies keys
by the **lean-chat fingerprint**, `SHA-256` of the same input (`docs/PLAN.md`, D7), so no lean-chat
decision depends on SHA-1.

**Transferable public key** (§10.1): a primary key, direct signatures, one or more user IDs each
followed by their signatures, then subkeys each followed by their signatures. `keyBlocks` groups a
packet stream this way. Signatures stay raw packets here; Stage 8 parses and verifies them.

Proved:
* `parsePublicKey_serialize`: every valid key parses back from its encoding.
* `serialize_of_parsePublicKey`: a parsed key re-encodes to exactly the bytes it came from, so its
  fingerprint is the fingerprint of those bytes (`fingerprint_of_parsePublicKey`).
* `serialize_injective`: different valid keys have different encodings.
-/

namespace LeanChat.OpenPGP

open Parser

/-! ## Algorithm identifiers -/

def algoEcdh : UInt8 := 18
def algoEdDsaLegacy : UInt8 := 22

/-- KDF hashes we can compute: SHA2-256 (8), SHA2-512 (10). -/
def supportedKdfHash (h : UInt8) : Bool := h == 8 || h == 10

/-- Key-wrap ciphers: AES-128 (7), AES-192 (8), AES-256 (9). -/
def supportedKdfCipher (c : UInt8) : Bool := c == 7 || c == 8 || c == 9

def hashAlgoName : UInt8 → String
  | 2 => "SHA1" | 8 => "SHA256" | 9 => "SHA384" | 10 => "SHA512" | 11 => "SHA224"
  | n => s!"algorithm {n.toNat}"

def cipherAlgoName : UInt8 → String
  | 7 => "AES128" | 8 => "AES192" | 9 => "AES256"
  | n => s!"algorithm {n.toNat}"

/-! ## Keys -/

/-- The algorithm-specific part of a key. Points are the 32 bytes after the `0x40` prefix. -/
inductive KeyMaterial where
  /-- EdDSALegacy (22) on Ed25519Legacy: a signing key. -/
  | ed25519 (point : List UInt8)
  /-- ECDH (18) on Curve25519Legacy, with its KDF hash and key-wrap cipher: an encryption key. -/
  | cv25519 (point : List UInt8) (kdfHash kdfCipher : UInt8)
  deriving Repr, DecidableEq, Inhabited

/-- A version 4 public key or subkey of our profile. -/
structure PublicKey where
  /-- Creation time, seconds since 1970-01-01 UTC. -/
  created : Nat
  material : KeyMaterial
  deriving Repr, DecidableEq, Inhabited

namespace KeyMaterial

def algo : KeyMaterial → UInt8
  | ed25519 _ => algoEdDsaLegacy
  | cv25519 .. => algoEcdh

def oid : KeyMaterial → List UInt8
  | ed25519 _ => ed25519LegacyOid
  | cv25519 .. => curve25519LegacyOid

def point : KeyMaterial → List UInt8
  | ed25519 p => p
  | cv25519 p _ _ => p

/-- What the encoding can represent, and what the parser accepts. -/
def Valid : KeyMaterial → Prop
  | ed25519 p => p.length = 32
  | cv25519 p h c => p.length = 32 ∧ supportedKdfHash h = true ∧ supportedKdfCipher c = true

/-- The point as an MPI: prefix `0x40`, so 263 bits. -/
def encodePoint (p : List UInt8) : List UInt8 := encodeMpi (0x40 :: p)

def serialize : KeyMaterial → List UInt8
  | ed25519 p => encodeOid ed25519LegacyOid ++ encodePoint p
  | cv25519 p h c => encodeOid curve25519LegacyOid ++ encodePoint p ++ [3, 1, h, c]

end KeyMaterial

namespace PublicKey

def Valid (k : PublicKey) : Prop := k.created < 2 ^ 32 ∧ k.material.Valid

/-- The packet body. -/
def serialize (k : PublicKey) : List UInt8 :=
  4 :: BigEndian.encodeList 4 k.created ++ k.material.algo :: k.material.serialize

end PublicKey

/-! ## Parsing -/

/-- A Curve25519 point MPI: `0x40` then exactly 32 bytes. -/
def curvePoint : Parser (List UInt8) := do
  match ← mpi with
  | b :: p =>
    if b = 0x40 ∧ p.length = 32 then return p
    else fail s!"curve point must be 0x40 followed by 32 bytes (got {p.length + 1} bytes, first {b.toNat})"
  | [] => fail "curve point is zero"

def keyMaterial (algo : UInt8) : Parser KeyMaterial :=
  if algo = algoEdDsaLegacy then do
    let o ← oid
    if o ≠ ed25519LegacyOid then fail s!"EdDSALegacy key on unsupported curve {oidDotted o}"
    let p ← curvePoint
    return .ed25519 p
  else if algo = algoEcdh then do
    let o ← oid
    if o ≠ curve25519LegacyOid then fail s!"ECDH key on unsupported curve {oidDotted o}"
    let p ← curvePoint
    match ← bytes 4 with
    | [n, r, h, c] =>
      if n ≠ 3 ∨ r ≠ 1 then fail "malformed ECDH KDF parameters"
      if supportedKdfHash h = false then fail s!"unsupported ECDH KDF hash {hashAlgoName h}"
      if supportedKdfCipher c = false then fail s!"unsupported ECDH key-wrap cipher {cipherAlgoName c}"
      return .cv25519 p h c
    | _ => fail "malformed ECDH KDF parameters"
  else
    fail s!"unsupported public-key algorithm {algo.toNat} (lean-chat supports 22 EdDSALegacy and 18 ECDH)"

def publicKeyBody : Parser PublicKey := do
  let v ← byte
  if v ≠ 4 then fail s!"unsupported key version {v.toNat} (lean-chat supports version 4)"
  let created := BigEndian.decodeList (← bytes 4)
  let algo ← byte
  let m ← keyMaterial algo
  return ⟨created, m⟩

/--
Parse a key packet body (tag 6 or 14). All input must be consumed.

As a last step the key is re-encoded and must equal the input. Every field encoding above is already
canonical (MPIs reject leading zeros, everything else is fixed-width or fixed-value), so this check is
not expected to reject anything the field parser accepts. It is there so that "a parsed key re-encodes to
its input", which fingerprints rely on, holds by construction (`serialize_of_parsePublicKey`).
-/
def parsePublicKey (body : List UInt8) : Except ParseError PublicKey :=
  match Parser.run publicKeyBody body with
  | .ok k => if k.serialize = body then .ok k else .error ⟨0, "key encoding is not canonical"⟩
  | .error e => .error e

/-! ## Proofs -/

theorem mpi_encodeMpi_eq (value : List UInt8) (h : (stripZeros value).length < 8192)
    (r : List UInt8) (pos : Nat) :
    ∃ pos', mpi ⟨encodeMpi value ++ r, pos⟩ = .ok (stripZeros value, ⟨r, pos'⟩) := by
  have := mpi_encodeMpi value h r pos
  revert this
  cases mpi ⟨encodeMpi value ++ r, pos⟩ with
  | error e => simp [Except.map]
  | ok x =>
    obtain ⟨a, ⟨crest, cpos⟩⟩ := x
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    exact ⟨cpos, rfl, rfl⟩

theorem oid_encodeOid_eq (o : List UInt8) (h1 : 1 ≤ o.length) (h2 : o.length < 255)
    (r : List UInt8) (pos : Nat) :
    ∃ pos', oid ⟨encodeOid o ++ r, pos⟩ = .ok (o, ⟨r, pos'⟩) := by
  have := oid_encodeOid o h1 h2 r pos
  revert this
  cases oid ⟨encodeOid o ++ r, pos⟩ with
  | error e => simp [Except.map]
  | ok x =>
    obtain ⟨a, ⟨crest, cpos⟩⟩ := x
    simp only [Except.map, Except.ok.injEq, Prod.mk.injEq]
    rintro ⟨rfl, rfl⟩
    exact ⟨cpos, rfl, rfl⟩

theorem curvePoint_encodePoint (p : List UInt8) (h : p.length = 32) (r : List UInt8) (pos : Nat) :
    ∃ pos', curvePoint ⟨KeyMaterial.encodePoint p ++ r, pos⟩ = .ok (p, ⟨r, pos'⟩) := by
  have hs : stripZeros (0x40 :: p) = 0x40 :: p := by simp [stripZeros]
  obtain ⟨pos', hm⟩ := mpi_encodeMpi_eq (0x40 :: p) (by rw [hs]; simp [h]) r pos
  rw [hs] at hm
  refine ⟨pos', ?_⟩
  simp only [curvePoint, KeyMaterial.encodePoint, bind_apply, hm, h, and_self, ↓reduceIte,
    pure_apply]

theorem keyMaterial_serialize (m : KeyMaterial) (hv : m.Valid) (r : List UInt8) (pos : Nat) :
    ∃ pos', keyMaterial m.algo ⟨m.serialize ++ r, pos⟩ = .ok (m, ⟨r, pos'⟩) := by
  cases m with
  | ed25519 p =>
    obtain ⟨p1, ho⟩ := oid_encodeOid_eq ed25519LegacyOid (by decide) (by decide)
      (KeyMaterial.encodePoint p ++ r) pos
    obtain ⟨p2, hp⟩ := curvePoint_encodePoint p hv r p1
    refine ⟨p2, ?_⟩
    simp only [keyMaterial, KeyMaterial.algo, KeyMaterial.serialize, ↓reduceIte, List.append_assoc,
      bind_apply, ho, ne_eq, not_true_eq_false, pure_apply, hp]
  | cv25519 p h c =>
    obtain ⟨hl, hh, hc⟩ := hv
    obtain ⟨p1, ho⟩ := oid_encodeOid_eq curve25519LegacyOid (by decide) (by decide)
      (KeyMaterial.encodePoint p ++ ([3, 1, h, c] ++ r)) pos
    obtain ⟨p2, hp⟩ := curvePoint_encodePoint p hl ([3, 1, h, c] ++ r) p1
    refine ⟨p2 + 4, ?_⟩
    have hb := bytes_append' 4 [3, 1, h, c] r p2 rfl
    simp only [keyMaterial, KeyMaterial.algo, KeyMaterial.serialize, algoEcdh, algoEdDsaLegacy,
      List.append_assoc, bind_apply, ho, hp, hb, hh, hc, ne_eq, not_true_eq_false, or_self,
      ↓reduceIte, pure_apply, Bool.true_eq_false, show (18 : UInt8) ≠ 22 by decide]

theorem publicKeyBody_serialize (k : PublicKey) (hv : k.Valid) :
    ∃ c, publicKeyBody ⟨k.serialize, 0⟩ = .ok (k, c) ∧ c.rest = [] := by
  obtain ⟨ht, hm⟩ := hv
  obtain ⟨pos', hk⟩ := keyMaterial_serialize k.material hm [] 6
  have hl := BigEndian.length_encodeList 4 k.created
  have hd := BigEndian.decodeList_encodeList 4 k.created (by simpa using ht)
  refine ⟨⟨[], pos'⟩, ?_, rfl⟩
  have hb := bytes_append' 4 (BigEndian.encodeList 4 k.created)
    (k.material.algo :: k.material.serialize) 1 hl
  simp only [List.append_nil] at hk
  simp only [publicKeyBody, PublicKey.serialize, List.cons_append, bind_apply, byte_cons, ne_eq,
    not_true_eq_false, ↓reduceIte, hb, hd, show 1 + 4 + 1 = 6 from rfl, hk, pure_apply]

/-- The key parser reads a valid key's encoding as a prefix of any input. -/
theorem publicKeyBody_prefix (k : PublicKey) (hv : k.Valid) (r : List UInt8) (pos : Nat) :
    ∃ pos', publicKeyBody ⟨k.serialize ++ r, pos⟩ = .ok (k, ⟨r, pos'⟩) := by
  obtain ⟨ht, hm⟩ := hv
  obtain ⟨pos', hk⟩ := keyMaterial_serialize k.material hm r (pos + 1 + 4 + 1)
  have hl := BigEndian.length_encodeList 4 k.created
  have hd := BigEndian.decodeList_encodeList 4 k.created (by simpa using ht)
  refine ⟨pos', ?_⟩
  have hb := bytes_append' 4 (BigEndian.encodeList 4 k.created)
    (k.material.algo :: (k.material.serialize ++ r)) (pos + 1) hl
  simp only [publicKeyBody, PublicKey.serialize, List.cons_append, List.append_assoc, bind_apply,
    byte_cons, ne_eq, not_true_eq_false, ↓reduceIte, hb, hd, hk, pure_apply]

/-- Every valid key parses back from its encoding. -/
theorem parsePublicKey_serialize (k : PublicKey) (hv : k.Valid) :
    parsePublicKey k.serialize = .ok k := by
  obtain ⟨c, hp, hc⟩ := publicKeyBody_serialize k hv
  simp [parsePublicKey, Parser.run, hp, hc]

/-- A parsed key re-encodes to exactly its input. -/
theorem serialize_of_parsePublicKey {body : List UInt8} {k : PublicKey}
    (h : parsePublicKey body = .ok k) : k.serialize = body := by
  unfold parsePublicKey at h
  split at h
  · split at h
    · rename_i k' _ he; cases h; exact he
    · cases h
  · cases h

/-- Different valid keys have different encodings. -/
theorem serialize_injective {k₁ k₂ : PublicKey} (h₁ : k₁.Valid) (h₂ : k₂.Valid)
    (h : k₁.serialize = k₂.serialize) : k₁ = k₂ := by
  have e₁ := parsePublicKey_serialize k₁ h₁
  rw [h, parsePublicKey_serialize k₂ h₂] at e₁
  cases e₁; rfl

/-! ## Fingerprints -/

/-- What a v4 fingerprint hashes: `0x99 ‖ length (2 bytes) ‖ body`. -/
def fingerprintInput (body : List UInt8) : List UInt8 :=
  0x99 :: BigEndian.encodeList 2 body.length ++ body

/-- The v4 fingerprint of a key packet body (20 bytes). Works for any v4 key, in our profile or not. -/
def fingerprintOfBody (body : List UInt8) : ByteArray :=
  Crypto.Hash.sha1 (Bytes.ofList (fingerprintInput body))

/-- The key ID: the last 8 bytes of a v4 fingerprint. -/
def keyIdOf (fingerprint : ByteArray) : ByteArray := fingerprint.extract 12 20

def PublicKey.fingerprint (k : PublicKey) : ByteArray := fingerprintOfBody k.serialize

def PublicKey.keyId (k : PublicKey) : ByteArray := keyIdOf k.fingerprint

theorem fingerprint_of_parsePublicKey {body : List UInt8} {k : PublicKey}
    (h : parsePublicKey body = .ok k) : k.fingerprint = fingerprintOfBody body := by
  rw [PublicKey.fingerprint, serialize_of_parsePublicKey h]

/-- The lean-chat fingerprint of a key packet body: SHA-256 of the v4 fingerprint input (32 bytes).
    This is the identity users compare and pin (`docs/PLAN.md`, D7). -/
def chatFingerprintOfBody (body : List UInt8) : ByteArray :=
  Crypto.Hash.sha256 (Bytes.ofList (fingerprintInput body))

def PublicKey.chatFingerprint (k : PublicKey) : ByteArray := chatFingerprintOfBody k.serialize

theorem chatFingerprint_of_parsePublicKey {body : List UInt8} {k : PublicKey}
    (h : parsePublicKey body = .ok k) : k.chatFingerprint = chatFingerprintOfBody body := by
  rw [PublicKey.chatFingerprint, serialize_of_parsePublicKey h]

/-- Uppercase hex, as gpg prints fingerprints and key IDs. -/
def upperHex (b : ByteArray) : String := (Hex.encode b).map Char.toUpper

/-- gpg's spaced fingerprint form: `1E28 B469 CF9F 8557 4FB4  B35F 267C 3808 01A6 D33E`. Groups of four
    hex digits, with a double space in the middle; also used for 32-byte lean-chat fingerprints. -/
def formatFingerprint (fpr : ByteArray) : String :=
  let groups := (List.range ((fpr.size + 1) / 2)).map fun i => upperHex (fpr.extract (2 * i) (2 * i + 2))
  let half := groups.length / 2
  " ".intercalate (groups.take half) ++ "  " ++ " ".intercalate (groups.drop half)

/-- gpg's short algorithm names. -/
def KeyMaterial.gpgName : KeyMaterial → String
  | ed25519 _ => "ed25519"
  | cv25519 .. => "cv25519"

/-! ## Transferable public keys -/

/-- A transferable public key (RFC 9580 §10.1). Signatures are kept as raw packets. -/
structure KeyBlock where
  primary : PublicKey
  directSigs : List Packet := []
  /-- Each user ID (raw bytes, normally UTF-8) with the signatures that follow it. -/
  userIds : List (List UInt8 × List Packet)
  /-- Each subkey with the signatures that follow it. -/
  subkeys : List (PublicKey × List Packet) := []
  deriving Inhabited, DecidableEq

/-- A component packet followed by its signatures. -/
abbrev Segment := Packet × List Packet

/-- Split a packet stream into segments: each non-signature packet with the signatures after it. -/
def segments (ps : List Packet) : Except String (List Segment) := do
  let rev ← ps.foldlM (init := ([] : List Segment)) fun acc p =>
    if p.tag = 2 then
      match acc with
      | (q, sigs) :: more => pure ((q, sigs ++ [p]) :: more)
      | [] => throw "key data starts with a signature instead of a public key"
    else pure ((p, []) :: acc)
  return rev.reverse

private def parseKeyPacket (what : String) (p : Packet) : Except String PublicKey :=
  match parsePublicKey p.body with
  | .ok k => .ok k
  | .error e => .error s!"{what}: {e}"

private def finish (b : KeyBlock) : Except String KeyBlock :=
  if b.userIds.isEmpty then
    .error s!"key {upperHex b.primary.fingerprint} has no user ID"
  else .ok { b with userIds := b.userIds.reverse, subkeys := b.subkeys.reverse }

/--
Group a packet stream into transferable public keys (one or more, as `gpg --export` writes them).
Order within a key: primary key, direct signatures, user IDs, subkeys. Anything else is an error:
secret keys, user attributes and trust packets are not part of our profile.
-/
def keyBlocks (ps : List Packet) : Except String (List KeyBlock) := do
  let segs ← segments ps
  -- Lists are built in reverse and put in order by `finish`.
  let (done, cur) ← segs.foldlM (init := (([] : List KeyBlock), (none : Option KeyBlock)))
    fun (done, cur) (p, sigs) => do
      match p.tag with
      | 6 =>
        let k ← parseKeyPacket "primary key" p
        let done ← match cur with
          | some b => do pure ((← finish b) :: done)
          | none => pure done
        pure (done, some { primary := k, directSigs := sigs, userIds := [] })
      | 13 =>
        match cur with
        | some b =>
          if b.subkeys.isEmpty then pure (done, some { b with userIds := (p.body, sigs) :: b.userIds })
          else throw "user ID after a subkey"
        | none => throw "user ID before any primary key"
      | 14 =>
        match cur with
        | some b =>
          if b.userIds.isEmpty then throw "subkey before any user ID"
          else
            let k ← parseKeyPacket "subkey" p
            pure (done, some { b with subkeys := (k, sigs) :: b.subkeys })
        | none => throw "subkey before any primary key"
      | t => throw s!"unexpected {tagName t} packet (tag {t}) in a public key"
  match cur with
  | some b => return ((← finish b) :: done).reverse
  | none => throw "no public key found"

end LeanChat.OpenPGP
