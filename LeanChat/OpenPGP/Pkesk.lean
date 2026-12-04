import LeanChat.OpenPGP.SecretKey
import LeanChat.Crypto.EcdhKdf
import LeanChat.Crypto.KeyWrap

/-!
# Public-key encrypted session keys for ECDH Curve25519 (RFC 9580 §5.1, §11.5)

The body of a PKESK packet (tag 1), version 3, for an ECDH (algorithm 18) Curve25519Legacy key:

```
03                       version 3
KK × 8                   key ID of the recipient's encryption subkey (all zeros: not disclosed)
12                       algorithm 18, ECDH
MPI(40 ‖ V)              the sender's ephemeral X25519 public key V
NN  C                    the wrapped session key, NN bytes
```

**Sender** (`encryptSessionKey`): picks an ephemeral scalar `e`, sends `V = X25519(e, 9)`, and computes
the shared secret `Z = X25519(e, R)` with the recipient's point `R`. The key-encryption key is
`KEK = KDF(Z, Param)` (`Crypto.EcdhKdf`), where

```
Param = OID of Curve25519Legacy ‖ 12 ‖ 03 01 hash cipher ‖ "Anonymous Sender    " ‖ fingerprint of R's subkey
```

with the KDF hash and key-wrap cipher taken from the recipient's key. Then
`C = AES-KW(KEK, PKCS5(cipher ‖ session key ‖ checksum))`, where the checksum is the sum of the session
key's bytes mod 65536.

**Recipient** (`decryptSessionKey`): `Z = X25519(s, V)` with its secret scalar `s`, the same KEK, then
unwrap, unpad, and check the cipher and checksum. Every failure after parsing gives the same error, so
the recipient reveals only whether the session key decrypted.

The fingerprint in `Param` is the v4 (SHA-1) fingerprint the format mandates (`docs/PLAN.md`, D7).

Proved:
* `parsePkesk_serialize` and `serialize_of_parsePkesk`: encoding roundtrip and canonical re-encoding.
* `decodeSessionKey_sessionKeyBlock`: the session key block decodes to what it encodes.
* `decryptSessionKey_encryptSessionKey`: under the primitive contracts, the holder of the recipient's
  secret recovers exactly the session key the sender encrypted.
-/

namespace LeanChat.OpenPGP

open Parser LeanChat.Crypto

/-- A version 3 PKESK for an ECDH Curve25519 key. -/
structure Pkesk where
  /-- The recipient subkey's key ID, or 8 zero bytes. -/
  keyId : List UInt8
  /-- The ephemeral X25519 public key (32 bytes, native little-endian). -/
  ephemeral : List UInt8
  /-- The AES-KW output. -/
  wrapped : List UInt8
  deriving Repr, DecidableEq, Inhabited

def Pkesk.serialize (p : Pkesk) : List UInt8 :=
  [3] ++ p.keyId ++ [algoEcdh] ++ KeyMaterial.encodePoint p.ephemeral ++
    [UInt8.ofNat p.wrapped.length] ++ p.wrapped

def Pkesk.Valid (p : Pkesk) : Prop :=
  p.keyId.length = 8 ∧ p.ephemeral.length = 32 ∧ p.wrapped.length < 256

def pkeskBody : Parser Pkesk := do
  let v ← byte
  if v ≠ 3 then fail s!"unsupported PKESK version {v.toNat} (lean-chat supports version 3)"
  let keyId ← bytes 8
  let algo ← byte
  if algo ≠ algoEcdh then
    fail s!"session key encrypted with public-key algorithm {algo.toNat} (lean-chat supports 18, ECDH)"
  let ephemeral ← curvePoint
  let n ← byte
  let wrapped ← bytes n.toNat
  return { keyId, ephemeral, wrapped }

/-- Parse a PKESK packet body (all of it); the encoding must be canonical. -/
def parsePkesk (body : List UInt8) : Except ParseError Pkesk :=
  match Parser.run pkeskBody body with
  | .ok p => if p.serialize = body then .ok p else .error ⟨0, "PKESK encoding is not canonical"⟩
  | .error e => .error e

/-- The key ID of a version 3 PKESK, read without parsing the rest. A message may carry PKESKs for
    other recipients, with algorithms we don't support; only ours need to parse. -/
def pkeskKeyId? (body : List UInt8) : Option (List UInt8) :=
  match body with
  | 3 :: rest => if rest.length ≥ 8 then some (rest.take 8) else none
  | _ => none

/-- The key ID of a PKESK that does not disclose its recipient. -/
def wildcardKeyId : List UInt8 := List.replicate 8 0

/-! ## The session key block -/

/-- Key lengths of the session key ciphers we accept: AES-128, AES-192, AES-256. -/
def cipherKeyLength : UInt8 → Option Nat
  | 7 => some 16
  | 8 => some 24
  | 9 => some 32
  | _ => none

/-- `cipher ‖ key ‖ checksum` (before padding and wrapping). -/
def sessionKeyBlock (algo : UInt8) (key : List UInt8) : List UInt8 :=
  [algo] ++ key ++ secretChecksum key

def decodeSessionKey (l : List UInt8) : Except String (UInt8 × List UInt8) :=
  match l with
  | [] => .error "empty session key"
  | algo :: rest =>
    match cipherKeyLength algo with
    | none => .error s!"unsupported session key cipher {cipherAlgoName algo}"
    | some n =>
      if rest.length ≠ n + 2 then .error "session key has the wrong length for its cipher"
      else if rest.drop n ≠ secretChecksum (rest.take n) then .error "session key checksum mismatch"
      else .ok (algo, rest.take n)

theorem decodeSessionKey_sessionKeyBlock {algo : UInt8} {key : List UInt8}
    (hk : cipherKeyLength algo = some key.length) :
    decodeSessionKey (sessionKeyBlock algo key) = .ok (algo, key) := by
  have hc : (secretChecksum key).length = 2 := BigEndian.length_encodeList 2 _
  simp [decodeSessionKey, sessionKeyBlock, hk, hc]

/-! ## Key derivation -/

/-- `"Anonymous Sender    "`: 20 bytes, part of the KDF parameters. -/
def anonymousSender : List UInt8 := Bytes.toList (Bytes.ofString "Anonymous Sender    ")

/-- The KDF parameters for a recipient subkey with KDF hash `h` and key-wrap cipher `c`. -/
def kdfParam (recipient : PublicKey) (h c : UInt8) : List UInt8 :=
  encodeOid curve25519LegacyOid ++ [algoEcdh, 3, 1, h, c] ++ anonymousSender ++
    Bytes.toList recipient.fingerprint

/-- The key-encryption key for `recipient` from the shared secret `z`; `none` for an unsupported KDF
    hash or cipher, or a signing key. -/
def kek? (recipient : PublicKey) (z : List UInt8) : Option Aes.Key :=
  match recipient.material with
  | .cv25519 _ h c => do
    let hash ← hashFn? h
    let n ← cipherKeyLength c
    EcdhKdf.deriveAesKey hash z (kdfParam recipient h c) n
  | .ed25519 _ => none

/-! ## Encrypting and decrypting the session key -/

/-- Encrypt a session key to `recipient` (an ECDH subkey) with the ephemeral scalar `e`. -/
def encryptSessionKey (recipient : PublicKey) (e : X25519.Scalar) (algo : UInt8) (key : List UInt8) :
    Option Pkesk :=
  match recipient.material with
  | .ed25519 _ => none
  | .cv25519 r _ _ => do
    let theirs : X25519.Point ← BytesN.ofBytes? (Bytes.ofList r)
    let v ← X25519.publicKey e
    let z ← X25519.sharedSecret e theirs
    let kek ← kek? recipient (Bytes.toList z.val)
    let wrapped ← KeyWrap.wrapList kek (KeyWrap.pkcs5Pad (sessionKeyBlock algo key))
    return { keyId := Bytes.toList recipient.keyId, ephemeral := Bytes.toList v.val, wrapped }

/-- The one error for a session key that does not decrypt, whatever the cause. -/
def sessionKeyError : String := "the session key could not be decrypted with this key"

/-- Decrypt the session key of `p` with the secret encryption subkey `k`: its cipher and key. -/
def decryptSessionKey (k : SecretKey) (p : Pkesk) : Except String (UInt8 × List UInt8) :=
  match k.pub.material with
  | .ed25519 _ => .error "a signing key cannot decrypt"
  | .cv25519 .. =>
    match (BytesN.ofBytes? (Bytes.ofList k.secret) : Option X25519.Scalar),
        (BytesN.ofBytes? (Bytes.ofList p.ephemeral) : Option X25519.Point) with
    | some s, some v =>
      match X25519.sharedSecret s v with
      | none => .error sessionKeyError
      | some z =>
        match kek? k.pub (Bytes.toList z.val) with
        | none => .error "unsupported KDF parameters on the decryption key"
        | some kek =>
          match (KeyWrap.unwrapList kek p.wrapped).bind KeyWrap.pkcs5Unpad with
          | none => .error sessionKeyError
          | some block =>
            match decodeSessionKey block with
            | .ok r => .ok r
            | .error _ => .error sessionKeyError
    | _, _ => .error "malformed X25519 secret or ephemeral key"

/-! ## Proofs -/

theorem pkeskBody_serialize (p : Pkesk) (hv : p.Valid) (pos : Nat) :
    ∃ pos', pkeskBody ⟨p.serialize, pos⟩ = .ok (p, ⟨[], pos'⟩) := by
  obtain ⟨hk, he, hw⟩ := hv
  obtain ⟨p1, hp⟩ := curvePoint_encodePoint p.ephemeral he (UInt8.ofNat p.wrapped.length :: p.wrapped)
    (pos + 1 + 8 + 1)
  have hn : (UInt8.ofNat p.wrapped.length).toNat = p.wrapped.length := Bytes.toNat_ofNat_of_lt hw
  have hb : bytes p.wrapped.length ⟨p.wrapped, p1 + 1⟩ = .ok (p.wrapped, ⟨[], p1 + 1 + p.wrapped.length⟩) := by
    simpa using bytes_append p.wrapped [] (p1 + 1)
  refine ⟨p1 + 1 + p.wrapped.length, ?_⟩
  simp only [pkeskBody, Pkesk.serialize, List.cons_append, List.nil_append, List.append_assoc,
    bind_apply, byte_cons, ne_eq, not_true_eq_false, ↓reduceIte, bytes_append' 8 _ _ _ hk, hp, hn,
    hb, pure_apply]

/-- Every valid PKESK parses back from its encoding. -/
theorem parsePkesk_serialize (p : Pkesk) (hv : p.Valid) : parsePkesk p.serialize = .ok p := by
  obtain ⟨q, h⟩ := pkeskBody_serialize p hv 0
  simp [parsePkesk, Parser.run, h]

/-- A parsed PKESK re-encodes to exactly its input. -/
theorem serialize_of_parsePkesk {body : List UInt8} {p : Pkesk} (h : parsePkesk body = .ok p) :
    p.serialize = body := by
  unfold parsePkesk at h
  split at h
  · split at h
    · rename_i he; cases h; exact he
    · cases h
  · cases h

/-- **The recipient recovers the session key.** If `R = X25519(s, 9)` is the point of the recipient
    subkey `k` and `s` its secret, then whatever `encryptSessionKey` produces for `k`'s public key,
    `decryptSessionKey k` returns the cipher and session key that were encrypted. -/
theorem decryptSessionKey_encryptSessionKey (h : Trust.Contracts.Primitives)
    (s : X25519.Scalar) (R : X25519.Point) (hR : X25519.publicKey s = some R)
    (k : SecretKey) (hsec : k.secret = Bytes.toList s.val) {kh kc : UInt8}
    (hmat : k.pub.material = .cv25519 (Bytes.toList R.val) kh kc)
    (e : X25519.Scalar) {algo : UInt8} {key : List UInt8} (hk : cipherKeyLength algo = some key.length)
    {p : Pkesk} (hp : encryptSessionKey k.pub e algo key = some p) :
    decryptSessionKey k p = .ok (algo, key) := by
  unfold encryptSessionKey at hp
  rw [hmat] at hp
  simp only [Bytes.ofList_toList, BytesN.ofBytes?_val, Option.bind_eq_bind, Option.bind_some] at hp
  cases hV : X25519.publicKey e with
  | none => simp [hV] at hp
  | some V =>
    cases hz : X25519.sharedSecret e R with
    | none => simp [hV, hz] at hp
    | some z =>
      cases hkek : kek? k.pub (Bytes.toList z.val) with
      | none => simp [hV, hz, hkek] at hp
      | some kek =>
        cases hw : KeyWrap.wrapList kek (KeyWrap.pkcs5Pad (sessionKeyBlock algo key)) with
        | none => simp [hV, hz, hkek, hw] at hp
        | some w =>
          simp only [hV, hz, hkek, hw, Option.bind_some, Option.pure_def, Option.some.injEq] at hp
          subst hp
          -- Both sides compute the same shared secret.
          have hag := X25519.agree h s e
          rw [hV, hR, Option.bind_some, Option.bind_some] at hag
          have hz' : X25519.sharedSecret s V = some z := by
            unfold X25519.sharedSecret at hz ⊢
            rw [hag]; exact hz
          have hu := KeyWrap.unwrapList_wrapList h kek _ w hw
          simp only [decryptSessionKey, hmat, hsec, Bytes.ofList_toList, BytesN.ofBytes?_val, hz', hkek,
            hu, Option.bind_some, KeyWrap.pkcs5Unpad_pkcs5Pad, decodeSessionKey_sessionKeyBlock hk]

end LeanChat.OpenPGP
