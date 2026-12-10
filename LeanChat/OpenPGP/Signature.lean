import LeanChat.OpenPGP.Subpacket
import LeanChat.OpenPGP.Key
import LeanChat.Crypto.Curve25519
import LeanChat.Trust.Contracts

/-!
# Version 4 signatures (RFC 9580 §5.2)

The body of a Signature packet (tag 2) in our profile:

```
04 TT 16 HH              version 4, signature type, algorithm 22 (EdDSALegacy), hash algorithm
LL LL  hashed area       subpackets covered by the signature
LL LL  unhashed area     subpackets not covered (only hints, such as the issuer key ID)
P0 P1                    first two bytes of the digest
MPI(r) MPI(s)            the Ed25519 signature, with leading zero bytes stripped from each half
```

**What is hashed** (§5.2.4): the signed data, then the trailer
`04 TT 16 HH ‖ hashed area (with its length) ‖ 04 FF ‖ length of that prefix (4 bytes)`. The signed
data depends on the signature type:
* `0x00` binary document: the bytes; `0x01` text document: the bytes with line endings made CRLF;
* `0x10`–`0x13` user ID certification: `99 ‖ len ‖ primary key ‖ B4 ‖ len (4 bytes) ‖ user ID`;
* `0x18` subkey binding: `99 ‖ len ‖ primary key ‖ 99 ‖ len ‖ subkey`.

EdDSALegacy signs the *digest* with Ed25519. Hashes: SHA2-256 (8) and SHA2-512 (10).

**Checks** (`verify`), all fail-closed:
1. the key is an Ed25519 signing key;
2. no critical subpacket we don't understand (a critical notation is understood only if it is the
   lean-chat tag), and a hashed creation time is present;
3. any issuer fingerprint or key ID names this key;
4. the hash is supported, the digest starts with the two stored bytes, and Ed25519 verifies.
Expiration times are parsed but not yet enforced; the key-import stage (S15) does that.

Proved:
* `parseSignature_serialize` and `serialize_of_parseSignature`: encoding roundtrip, and a parsed
  signature re-encodes to exactly its input (so the hashed area we hash is the one received).
* `verifyCrypto_sign`: under the primitive contracts, a signature made by `sign` passes the
  cryptographic check under the signer's public key.
-/

namespace LeanChat.OpenPGP

open Parser

/-! ## Signatures -/

/-- A version 4 EdDSALegacy signature. -/
structure Signature where
  sigType : UInt8
  hashAlgo : UInt8
  hashed : List RawSubpacket
  unhashed : List RawSubpacket
  /-- The first two bytes of the digest. -/
  hashPrefix : List UInt8
  /-- The two halves of the Ed25519 signature, leading zeros stripped (as MPIs). -/
  r : List UInt8
  s : List UInt8
  deriving Repr, DecidableEq, Inhabited

def sigTypeName : UInt8 → String
  | 0x00 => "binary document"
  | 0x01 => "text document"
  | 0x10 => "generic certification"
  | 0x11 => "persona certification"
  | 0x12 => "casual certification"
  | 0x13 => "positive certification"
  | 0x18 => "subkey binding"
  | 0x19 => "primary key binding"
  | 0x1F => "direct key"
  | 0x20 => "key revocation"
  | 0x28 => "subkey revocation"
  | 0x30 => "certification revocation"
  | t => s!"type 0x{(Hex.encode (ByteArray.mk #[t]))}"

/-- An area with its 2-byte length. -/
def encodeArea (l : List RawSubpacket) : List UInt8 :=
  BigEndian.encodeList 2 (encodeSubpackets l).length ++ encodeSubpackets l

def Signature.serialize (sig : Signature) : List UInt8 :=
  [4, sig.sigType, algoEdDsaLegacy, sig.hashAlgo] ++ encodeArea sig.hashed ++ encodeArea sig.unhashed ++
    sig.hashPrefix ++ encodeMpi sig.r ++ encodeMpi sig.s

def Signature.Valid (sig : Signature) : Prop :=
  (∀ sp ∈ sig.hashed, sp.Valid) ∧ (∀ sp ∈ sig.unhashed, sp.Valid) ∧
  (encodeSubpackets sig.hashed).length < 2 ^ 16 ∧ (encodeSubpackets sig.unhashed).length < 2 ^ 16 ∧
  sig.hashPrefix.length = 2 ∧
  stripZeros sig.r = sig.r ∧ sig.r.length < 8192 ∧ stripZeros sig.s = sig.s ∧ sig.s.length < 8192

/-! ## Parsing -/

def area : Parser (List RawSubpacket) := do
  let n := BigEndian.decodeList (← bytes 2)
  let bs ← bytes n
  match parseSubpackets bs with
  | .ok l => return l
  | .error e => fail s!"malformed subpacket area ({e})"

def signatureBody : Parser Signature := do
  let v ← byte
  if v ≠ 4 then fail s!"unsupported signature version {v.toNat} (lean-chat supports version 4)"
  let sigType ← byte
  let pubAlgo ← byte
  let hashAlgo ← byte
  let hashed ← area
  let unhashed ← area
  let hashPrefix ← bytes 2
  if pubAlgo ≠ algoEdDsaLegacy then
    fail s!"unsupported signature algorithm {pubAlgo.toNat} (lean-chat supports 22 EdDSALegacy)"
  let r ← mpi
  let s ← mpi
  return { sigType, hashAlgo, hashed, unhashed, hashPrefix, r, s }

/--
Parse a signature packet body. All input must be consumed, and the signature must re-encode to
exactly its input: subpacket lengths in their shortest form. That makes the hashed area we hash the
one received (`serialize_of_parseSignature`). gpg writes this form.
-/
def parseSignature (body : List UInt8) : Except ParseError Signature :=
  match Parser.run signatureBody body with
  | .ok sig =>
    if sig.serialize = body then .ok sig
    else .error ⟨0, "signature encoding is not canonical (a subpacket length is not in its shortest form)"⟩
  | .error e => .error e

theorem area_encodeArea (l : List RawSubpacket) (hv : ∀ sp ∈ l, sp.Valid)
    (hl : (encodeSubpackets l).length < 2 ^ 16) (r : List UInt8) (pos : Nat) :
    ∃ pos', area ⟨encodeArea l ++ r, pos⟩ = .ok (l, ⟨r, pos'⟩) := by
  have hl2 := BigEndian.length_encodeList 2 (encodeSubpackets l).length
  have hd := BigEndian.decodeList_encodeList 2 (encodeSubpackets l).length (by simpa using hl)
  refine ⟨pos + 2 + (encodeSubpackets l).length, ?_⟩
  simp only [area, encodeArea, List.append_assoc, bind_apply, bytes_append' 2 _ _ _ hl2, hd,
    bytes_append, parseSubpackets_encodeSubpackets l hv, pure_apply]

theorem signatureBody_serialize (sig : Signature) (hv : sig.Valid) :
    ∃ c, signatureBody ⟨sig.serialize, 0⟩ = .ok (sig, c) ∧ c.rest = [] := by
  obtain ⟨hh, hu, hhl, hul, hp, hr, hrl, hs, hsl⟩ := hv
  obtain ⟨p1, h1⟩ := area_encodeArea sig.hashed hh hhl
    (encodeArea sig.unhashed ++ (sig.hashPrefix ++ (encodeMpi sig.r ++ encodeMpi sig.s))) 4
  obtain ⟨p2, h2⟩ := area_encodeArea sig.unhashed hu hul
    (sig.hashPrefix ++ (encodeMpi sig.r ++ encodeMpi sig.s)) p1
  obtain ⟨p3, h3⟩ := mpi_encodeMpi_eq sig.r (by rw [hr]; exact hrl) (encodeMpi sig.s) (p2 + 2)
  obtain ⟨p4, h4⟩ := mpi_encodeMpi_eq sig.s (by rw [hs]; exact hsl) [] p3
  rw [hr] at h3
  rw [hs, List.append_nil] at h4
  refine ⟨⟨[], p4⟩, ?_, rfl⟩
  simp only [signatureBody, Signature.serialize, List.cons_append, List.nil_append, List.append_assoc,
    bind_apply, byte_cons, ne_eq, not_true_eq_false, ↓reduceIte,
    show 0 + 1 + 1 + 1 + 1 = 4 from rfl, h1, h2, bytes_append' 2 _ _ _ hp, h3, h4, pure_apply]

/-- Every valid signature parses back from its encoding. -/
theorem parseSignature_serialize (sig : Signature) (hv : sig.Valid) :
    parseSignature sig.serialize = .ok sig := by
  obtain ⟨c, hp, hc⟩ := signatureBody_serialize sig hv
  simp [parseSignature, Parser.run, hp, hc]

/-- A parsed signature re-encodes to exactly its input. -/
theorem serialize_of_parseSignature {body : List UInt8} {sig : Signature}
    (h : parseSignature body = .ok sig) : sig.serialize = body := by
  unfold parseSignature at h
  split at h
  · split at h
    · rename_i _ he; cases h; exact he
    · cases h
  · cases h

/-! ## Signed data -/

/-- How a key enters a hash: `99 ‖ length (2 bytes) ‖ key body`, as for its fingerprint. -/
def keyHashInput (k : PublicKey) : List UInt8 := fingerprintInput k.serialize

/-- Signed data of a user ID certification (types `0x10`–`0x13`). -/
def userIdHashInput (primary : PublicKey) (uid : List UInt8) : List UInt8 :=
  keyHashInput primary ++ [0xB4] ++ BigEndian.encodeList 4 uid.length ++ uid

/-- Signed data of a subkey binding (type `0x18`). -/
def subkeyHashInput (primary sub : PublicKey) : List UInt8 := keyHashInput primary ++ keyHashInput sub

/-- Text with every line ending as CRLF: a lone LF becomes CR LF. -/
def canonicalText (doc : List UInt8) : List UInt8 :=
  let (out, _) := doc.foldl (init := (#[], (0 : UInt8))) fun (out, prev) b =>
    if b == 0x0A && prev != 0x0D then (out.push 0x0D |>.push 0x0A, b) else (out.push b, b)
  out.toList

/-- Signed data of a document signature (types `0x00` and `0x01`). -/
def documentHashInput (sigType : UInt8) (doc : List UInt8) : List UInt8 :=
  if sigType = 0x01 then canonicalText doc else doc

/-! ## Digest -/

def hashFn? : UInt8 → Option (ByteArray → ByteArray)
  | 8 => some Crypto.Hash.sha256
  | 10 => some Crypto.Hash.sha512
  | _ => none

/-- The hashed part of the signature: `04 TT 16 HH ‖ hashed area`. -/
def hashedHeader (sigType hashAlgo : UInt8) (hashed : List RawSubpacket) : List UInt8 :=
  [4, sigType, algoEdDsaLegacy, hashAlgo] ++ encodeArea hashed

/-- What follows the signed data in the hash. -/
def trailer (sigType hashAlgo : UInt8) (hashed : List RawSubpacket) : List UInt8 :=
  let h := hashedHeader sigType hashAlgo hashed
  h ++ [4, 0xFF] ++ BigEndian.encodeList 4 h.length

def digest? (sigType hashAlgo : UInt8) (hashed : List RawSubpacket) (data : List UInt8) :
    Option ByteArray :=
  (hashFn? hashAlgo).map fun hash => hash (Bytes.ofList (data ++ trailer sigType hashAlgo hashed))

def Signature.digest? (sig : Signature) (data : List UInt8) : Option ByteArray :=
  OpenPGP.digest? sig.sigType sig.hashAlgo sig.hashed data

/-! ## Signing and verifying -/

/-- `l` padded on the left with zeros to `n` bytes. -/
def padLeft (n : Nat) (l : List UInt8) : List UInt8 := List.replicate (n - l.length) 0 ++ l

theorem padLeft_stripZeros (l : List UInt8) : padLeft l.length (stripZeros l) = l := by
  induction l with
  | nil => rfl
  | cons b rest ih =>
    unfold padLeft at ih ⊢
    have hle := length_stripZeros_le rest
    by_cases hb : b = 0
    · simp only [stripZeros, hb, ↓reduceIte, List.length_cons]
      rw [show rest.length + 1 - (stripZeros rest).length = (rest.length - (stripZeros rest).length) + 1
        by omega, List.replicate_succ, List.cons_append, ih]
    · simp [stripZeros, hb]

/-- The 64-byte Ed25519 signature `r ‖ s`, with each half padded back to 32 bytes. -/
def Signature.ed25519? (sig : Signature) : Option Crypto.Ed25519.Signature :=
  if sig.r.length ≤ 32 ∧ sig.s.length ≤ 32 then
    BytesN.ofBytes? (Bytes.ofList (padLeft 32 sig.r ++ padLeft 32 sig.s))
  else none

/-- The unhashed hint our signatures carry, as gpg's do: the issuer key ID. -/
def issuerHints (key : PublicKey) : List RawSubpacket :=
  [Subpacket.issuerKeyId (Bytes.toList key.keyId)]

/-- Sign `data` (already in its hashed form, see "Signed data") with an Ed25519 seed. -/
def sign (seed : Crypto.Ed25519.Seed) (sigType hashAlgo : UInt8) (hashed unhashed : List RawSubpacket)
    (data : List UInt8) : Option Signature := do
  let d ← digest? sigType hashAlgo hashed data
  let e ← Crypto.Ed25519.sign seed d
  let bs := Bytes.toList e.val
  return { sigType, hashAlgo, hashed, unhashed, hashPrefix := (Bytes.toList d).take 2,
           r := stripZeros (bs.take 32), s := stripZeros (bs.drop 32) }

/-- The cryptographic part of verification: supported hash, digest prefix, Ed25519. -/
def verifyCrypto (pk : Crypto.Ed25519.PublicKey) (sig : Signature) (data : List UInt8) :
    Except String Unit :=
  match sig.digest? data with
  | none => .error s!"unsupported hash algorithm {hashAlgoName sig.hashAlgo}"
  | some d =>
    if (Bytes.toList d).take 2 ≠ sig.hashPrefix then
      .error "the digest does not match the signature's hash prefix (wrong data or key)"
    else match sig.ed25519? with
      | none => .error "signature value is longer than 64 bytes"
      | some e => if Crypto.Ed25519.verify pk d e then .ok () else .error "bad signature"

theorem verifyCrypto_sign (h : Trust.Contracts.Primitives) (seed : Crypto.Ed25519.Seed)
    (pk : Crypto.Ed25519.PublicKey) (hpk : Crypto.Ed25519.publicKey seed = some pk)
    {sigType hashAlgo : UInt8} {hashed unhashed : List RawSubpacket} {data : List UInt8}
    {sig : Signature} (hs : sign seed sigType hashAlgo hashed unhashed data = some sig) :
    verifyCrypto pk sig data = .ok () := by
  unfold sign at hs
  cases hd : digest? sigType hashAlgo hashed data with
  | none => simp [hd] at hs
  | some d =>
    cases he : Crypto.Ed25519.sign seed d with
    | none => simp [hd, he] at hs
    | some e =>
      simp only [hd, he, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
      subst hs
      have hsz : (Bytes.toList e.val).length = 64 := by rw [← Bytes.size_eq_length]; exact e.property
      have ht : (Bytes.toList e.val |>.take 32).length = 32 := by simp [hsz]
      have hdr : (Bytes.toList e.val |>.drop 32).length = 32 := by simp [hsz]
      have hpr := padLeft_stripZeros (Bytes.toList e.val |>.take 32)
      have hps := padLeft_stripZeros (Bytes.toList e.val |>.drop 32)
      rw [ht] at hpr
      rw [hdr] at hps
      have hl1 := length_stripZeros_le (Bytes.toList e.val |>.take 32)
      have hl2 := length_stripZeros_le (Bytes.toList e.val |>.drop 32)
      have hsig : (Signature.mk sigType hashAlgo hashed unhashed ((Bytes.toList d).take 2)
          (stripZeros ((Bytes.toList e.val).take 32))
          (stripZeros ((Bytes.toList e.val).drop 32))).ed25519? = some e := by
        simp only [Signature.ed25519?, show (stripZeros ((Bytes.toList e.val).take 32)).length ≤ 32 by omega,
          show (stripZeros ((Bytes.toList e.val).drop 32)).length ≤ 32 by omega, and_self, ↓reduceIte,
          hpr, hps, List.take_append_drop, Bytes.ofList_toList, BytesN.ofBytes?_val]
      -- The signature verifies by the Ed25519 contract.
      have hv : Crypto.Ed25519.verify pk d e = true := by
        unfold Crypto.Ed25519.publicKey at hpk
        unfold Crypto.Ed25519.sign at he
        have hsizes := h.ed25519Sizes seed.val d seed.property
        rw [BytesN.ofBytes?_of_size hsizes.1, Option.some.injEq] at hpk
        rw [BytesN.ofBytes?_of_size hsizes.2, Option.some.injEq] at he
        subst hpk; subst he
        exact h.ed25519Correct seed.val d seed.property
      simp only [verifyCrypto, Signature.digest?, hd, ne_eq, not_true_eq_false, ↓reduceIte, hsig, hv]

/-! ## Policy checks -/

def Signature.creationTime? (sig : Signature) : Option Nat :=
  (Subpacket.find? sig.hashed Subpacket.creationTimeType).bind Subpacket.time?

/-- The issuer key ID: from an issuer key ID subpacket, else from an issuer fingerprint. -/
def Signature.issuerKeyId? (sig : Signature) : Option (List UInt8) :=
  match Subpacket.find? (sig.hashed ++ sig.unhashed) Subpacket.issuerKeyIdType with
  | some id => some id
  | none => (Subpacket.find? (sig.hashed ++ sig.unhashed) Subpacket.issuerFingerprintType).map (·.drop 13)

/-- Seconds after its creation that the signature expires (hashed; `0` or absent: never). -/
def Signature.sigExpiration? (sig : Signature) : Option Nat :=
  (Subpacket.find? sig.hashed Subpacket.sigExpirationType).bind Subpacket.time?

/-- Seconds after the key's creation that the key expires, from a self-signature (hashed; `0` or
    absent: never). -/
def Signature.keyExpiration? (sig : Signature) : Option Nat :=
  (Subpacket.find? sig.hashed Subpacket.keyExpirationType).bind Subpacket.time?

/-- The key flags of a (self-)signature: its first key flags byte. -/
def Signature.keyFlags? (sig : Signature) : Option UInt8 :=
  (Subpacket.find? sig.hashed Subpacket.keyFlagsType).bind (·.head?)

/-- Whether the signature carries the lean-chat tag in its **hashed** area (`docs/PLAN.md` §2.2). -/
def Signature.hasChatTag (sig : Signature) : Bool := (notations sig.hashed).contains chatTag

/-- Whether the signature carries the rotation tag in its hashed area (`docs/PLAN.md` §10.4). -/
def Signature.hasRotationTag (sig : Signature) : Bool := (notations sig.hashed).contains rotationTag

/-- Whether the signature carries the access tag in its hashed area (Stage 49). -/
def Signature.hasAccessTag (sig : Signature) : Bool := (notations sig.hashed).contains accessTag

/-- Critical subpackets must be understood; a hashed creation time must be present. -/
def checkSubpackets (sig : Signature) : Except String Unit := do
  for sp in sig.hashed ++ sig.unhashed do
    if sp.critical then
      if !Subpacket.knownTypes.contains sp.type then
        throw s!"critical subpacket of type {sp.type.toNat} is not understood"
      if sp.type = Subpacket.notationType && Notation.decode? sp.data != some chatTag &&
          Notation.decode? sp.data != some rotationTag then
        throw "critical notation is not understood"
  if sig.creationTime?.isNone then throw "signature has no hashed creation time"

/-- Issuer subpackets, if any, must name `key`. -/
def checkIssuer (key : PublicKey) (sig : Signature) : Except String Unit := do
  let fpr := Bytes.toList key.fingerprint
  for sp in sig.hashed ++ sig.unhashed do
    if sp.type = Subpacket.issuerFingerprintType && sp.data != 4 :: fpr then
      throw s!"signature names issuer {upperHex (Bytes.ofList (sp.data.drop 1))}, not {upperHex key.fingerprint}"
    if sp.type = Subpacket.issuerKeyIdType && sp.data != Bytes.toList key.keyId then
      throw s!"signature names issuer key ID {upperHex (Bytes.ofList sp.data)}, not {upperHex key.keyId}"

/-- Verify `sig` by `key` over `data` (in its hashed form, see "Signed data"). -/
def verify (key : PublicKey) (sig : Signature) (data : List UInt8) : Except String Unit := do
  let pk ← match key.material with
    | .ed25519 p => match BytesN.ofBytes? (Bytes.ofList p) with
      | some pk => pure pk
      | none => throw "malformed Ed25519 key"
    | .cv25519 .. => throw "an encryption key cannot make signatures"
  checkSubpackets sig
  checkIssuer key sig
  verifyCrypto pk sig data

/-- Verify a document signature (types `0x00`, `0x01`). -/
def verifyDocument (key : PublicKey) (sig : Signature) (doc : List UInt8) : Except String Unit := do
  if sig.sigType ≠ 0x00 ∧ sig.sigType ≠ 0x01 then
    throw s!"not a document signature ({sigTypeName sig.sigType})"
  verify key sig (documentHashInput sig.sigType doc)

/-! ## Self-signatures of a transferable key -/

/-- The result of checking one signature of a key. -/
structure SigReport where
  /-- What the signature is on, e.g. `user ID "Alice"` or `subkey D327…`. -/
  target : String
  sigType : UInt8
  created : Option Nat
  keyFlags : Option UInt8
  result : Except String Unit

/-- Check one signature packet as a self-signature by `primary` over `data`. -/
def checkKeySig (primary : PublicKey) (target : String) (allowed : List UInt8)
    (data : List UInt8) (p : Packet) : SigReport :=
  match parseSignature p.body with
  | .error e => ⟨target, 0, none, none, .error s!"malformed signature: {e}"⟩
  | .ok sig =>
    let result :=
      if !allowed.contains sig.sigType then .error s!"unexpected {sigTypeName sig.sigType} signature here"
      else verify primary sig data
    ⟨target, sig.sigType, sig.creationTime?, sig.keyFlags?, result⟩

/-- User ID certifications (`0x10`–`0x13`) by the primary key. -/
def userIdReports (b : KeyBlock) : List SigReport :=
  b.userIds.flatMap fun (uid, sigs) =>
    let target := s!"user ID \"{(String.fromUTF8? (Bytes.ofList uid)).getD "?"}\""
    sigs.map (checkKeySig b.primary target [0x10, 0x11, 0x12, 0x13] (userIdHashInput b.primary uid))

/-- Bindings (`0x18`) of one subkey by the primary key. -/
def subkeyReports (b : KeyBlock) (k : PublicKey) (sigs : List Packet) : List SigReport :=
  sigs.map (checkKeySig b.primary s!"subkey {upperHex k.keyId}" [0x18] (subkeyHashInput b.primary k))

/-- Check every signature in a key block as a self-signature by its primary key. Direct-key
    signatures are reported as unsupported. -/
def selfSignatureReports (b : KeyBlock) : List SigReport :=
  let direct := b.directSigs.map fun _ =>
    (⟨"primary key", 0x1F, none, none, .error "direct-key signatures are not supported"⟩ : SigReport)
  direct ++ userIdReports b ++ b.subkeys.flatMap (fun (k, sigs) => subkeyReports b k sigs)

/-- Key flags from the most recent good signature among `reports`. -/
def flagsFrom (reports : List SigReport) : Option UInt8 :=
  let good := reports.filter (·.result matches .ok ())
  let latest := good.foldl (init := (none : Option SigReport)) fun best r =>
    match best with
    | some b => if (r.created.getD 0) ≥ (b.created.getD 0) then some r else some b
    | none => some r
  latest.bind (·.keyFlags)

/-- gpg's usage letters for key flags: S(ign), C(ertify), E(ncrypt), A(uthenticate). -/
def usageLetters (flags : UInt8) : String :=
  (if flags &&& Subpacket.flagSign != 0 then "S" else "") ++
  (if flags &&& Subpacket.flagCertify != 0 then "C" else "") ++
  (if flags &&& (Subpacket.flagEncryptComms ||| Subpacket.flagEncryptStorage) != 0 then "E" else "") ++
  (if flags &&& Subpacket.flagAuthenticate != 0 then "A" else "")

end LeanChat.OpenPGP
