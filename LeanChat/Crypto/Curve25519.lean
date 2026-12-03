import LeanChat.Trust.Contracts
import LeanChat.Util.Bytes

/-!
# Curve25519: X25519 key agreement and Ed25519 signatures

Typed wrappers around the Monocypher primitives. As in `LeanChat.Crypto.Aes`, the results are
`Option`s that are `none` only if the C side broke its size contract. Under `Trust.Contracts.Primitives`,
key agreement agrees (`X25519.agree`), and honest signatures verify (`Ed25519.verify_sign`).
-/

namespace LeanChat.Crypto

open Trust

namespace X25519

/-- A secret scalar (32 bytes; clamped by the primitive, RFC 7748 §5). -/
abbrev Scalar := BytesN 32
/-- A public u-coordinate (32 bytes, little-endian). -/
abbrev Point := BytesN 32

/-- The base point u = 9. -/
def basePoint : Point := ⟨Contracts.x25519BasePoint, Contracts.x25519BasePoint_size⟩

/-- X25519: `[clamp(s)] · p`. -/
def scalarMult (s : Scalar) (p : Point) : Option Point :=
  BytesN.ofBytes? (FFI.x25519 s.val p.val)

/-- The public key of a secret scalar. -/
def publicKey (s : Scalar) : Option Point := scalarMult s basePoint

/-- The shared secret of our scalar and their public key. `none` for an all-zero result, which happens
    exactly when their point has small order (RFC 7748 §6.1 recommends this check). -/
def sharedSecret (s : Scalar) (theirs : Point) : Option (BytesN 32) := do
  let r ← scalarMult s theirs
  if r.val.data.all (· == 0) then none else some r

theorem scalarMult_eq (h : Contracts.Primitives) (s : Scalar) (p : Point) :
    scalarMult s p = some ⟨FFI.x25519 s.val p.val, h.x25519Size _ _ s.property p.property⟩ :=
  BytesN.ofBytes?_of_size _

/-- Diffie–Hellman agreement: both sides compute the same point. -/
theorem agree (h : Contracts.Primitives) (a b : Scalar) :
    (publicKey b).bind (scalarMult a) = (publicKey a).bind (scalarMult b) := by
  simp only [publicKey, scalarMult_eq h, Option.bind_some]
  congr 1
  exact Subtype.ext (h.x25519Agree a.val b.val a.property b.property)

end X25519

namespace Ed25519

/-- A secret key: the 32-byte seed (RFC 8032 §5.1.5), as OpenPGP stores it. -/
abbrev Seed := BytesN 32
abbrev PublicKey := BytesN 32
abbrev Signature := BytesN 64

def publicKey (seed : Seed) : Option PublicKey :=
  BytesN.ofBytes? (FFI.ed25519PublicKey seed.val)

def sign (seed : Seed) (msg : ByteArray) : Option Signature :=
  BytesN.ofBytes? (FFI.ed25519Sign seed.val msg)

def verify (pk : PublicKey) (msg : ByteArray) (sig : Signature) : Bool :=
  FFI.ed25519Verify pk.val msg sig.val

/-- Correctness: a signature made with a seed verifies under that seed's public key. -/
theorem verify_sign (h : Contracts.Primitives) (seed : Seed) (msg : ByteArray) :
    (do let pk ← publicKey seed; let sig ← sign seed msg; pure (verify pk msg sig)) = some true := by
  have hs := h.ed25519Sizes seed.val msg seed.property
  simp only [publicKey, sign, BytesN.ofBytes?_of_size hs.1, BytesN.ofBytes?_of_size hs.2,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, verify]
  rw [h.ed25519Correct seed.val msg seed.property]

end Ed25519

end LeanChat.Crypto
