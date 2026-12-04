import LeanChat.OpenPGP.SecretKey
import LeanChat.Crypto.Random
import Std.Time

/-!
# Key generation (profile D1)

A new identity is a transferable key with:
* a primary Ed25519 key (EdDSALegacy) that certifies and signs;
* one user ID, with a positive certification (`0x13`) by the primary key, carrying the preferences:
  AES-256 only, SHA2-256 then SHA2-512, no compression, and the SEIPDv1 (MDC) feature;
* a Curve25519 ECDH subkey that encrypts, with KDF SHA2-256 / AES-256 key wrap, bound by a subkey
  binding signature (`0x18`).

All signatures use SHA2-256 and carry the issuer fingerprint (hashed) and key ID (unhashed), as gpg's do.

`generate` is a pure function of the random inputs, so tests can reproduce a key byte for byte;
`generateIO` draws them from the OS CSPRNG (`Crypto.Random`).
-/

namespace LeanChat.OpenPGP.KeyGen

/-- Clamp a little-endian X25519 scalar (RFC 7748 §5): clear the 3 low bits, clear bit 255, set bit
    254. OpenPGP stores Curve25519 secrets clamped. -/
def clamp (s : List UInt8) : List UInt8 :=
  (s.set 0 (s.getD 0 0 &&& 248)).set 31 ((s.getD 31 0 &&& 127) ||| 64)

/-- The KDF parameters of our encryption subkeys: SHA2-256, AES-256. -/
def kdfHash : UInt8 := 8
def kdfCipher : UInt8 := 9

/-- Hashed subpackets of the user ID self-signature. -/
def certificationSubpackets (primary : PublicKey) (created : Nat) (expires : Nat := 0) : List RawSubpacket :=
  [Subpacket.issuerFingerprint (Bytes.toList primary.fingerprint),
   Subpacket.creationTime created] ++
  (if expires = 0 then [] else [Subpacket.keyExpiration expires]) ++
  [Subpacket.keyFlags (Subpacket.flagCertify ||| Subpacket.flagSign),
   Subpacket.prefSymmetric [9],
   Subpacket.prefHash [8, 10],
   Subpacket.prefCompression [0],
   Subpacket.features Subpacket.featureSeipdV1]

/-- Hashed subpackets of the subkey binding signature. -/
def bindingSubpackets (primary : PublicKey) (created : Nat) (expires : Nat := 0) : List RawSubpacket :=
  [Subpacket.issuerFingerprint (Bytes.toList primary.fingerprint),
   Subpacket.creationTime created] ++
  (if expires = 0 then [] else [Subpacket.keyExpiration expires]) ++
  [Subpacket.keyFlags (Subpacket.flagEncryptComms ||| Subpacket.flagEncryptStorage)]

/-- The random and caller-chosen inputs of a new identity. -/
structure Params where
  /-- The user ID, normally `Name <email>` in UTF-8. -/
  userId : List UInt8
  /-- Creation time of the keys and signatures (seconds since 1970). -/
  created : Nat
  signSeed : Crypto.Ed25519.Seed
  /-- Clamped before use. -/
  encScalar : Crypto.X25519.Scalar
  /-- Seconds after creation that both keys expire; `0`: never. -/
  expires : Nat := 0

/-- A new identity from its inputs. `none` only if a primitive broke its size contract. -/
def generate (p : Params) : Option SecretKeyBlock := do
  let edPub ← Crypto.Ed25519.publicKey p.signSeed
  let primary : PublicKey := ⟨p.created, .ed25519 (Bytes.toList edPub.val)⟩
  let scalar := clamp (Bytes.toList p.encScalar.val)
  let sc : Crypto.X25519.Scalar ← BytesN.ofBytes? (Bytes.ofList scalar)
  let xPub ← Crypto.X25519.publicKey sc
  let sub : PublicKey := ⟨p.created, .cv25519 (Bytes.toList xPub.val) kdfHash kdfCipher⟩
  let cert ← sign p.signSeed 0x13 8 (certificationSubpackets primary p.created p.expires) (issuerHints primary)
    (userIdHashInput primary p.userId)
  let binding ← sign p.signSeed 0x18 8 (bindingSubpackets primary p.created p.expires) (issuerHints primary)
    (subkeyHashInput primary sub)
  return {
    pub := { primary, userIds := [(p.userId, [⟨2, cert.serialize⟩])],
             subkeys := [(sub, [⟨2, binding.serialize⟩])] }
    primarySecret := Bytes.toList p.signSeed.val
    subkeySecrets := [scalar] }

/-- The current time in seconds since 1970 (UTC). -/
def now : IO Nat := do
  let t ← Std.Time.Timestamp.now
  return t.toSecondsSinceUnixEpoch.val.toNat

/-- A new identity with fresh secrets from the OS CSPRNG, created now. -/
def generateIO (userId : List UInt8) (expires : Nat := 0) : IO SecretKeyBlock := do
  let created ← now
  let signSeed ← Crypto.Random.bytesN 32
  let encScalar ← Crypto.Random.bytesN 32
  match generate { userId, created, signSeed, encScalar, expires } with
  | some b => pure b
  | none => throw (IO.userError "key generation failed: a primitive returned a result of the wrong size")

end LeanChat.OpenPGP.KeyGen
