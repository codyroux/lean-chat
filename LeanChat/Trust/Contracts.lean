import LeanChat.Trust.FFI

/-!
# Functional contracts of the C primitives

The `@[extern]` functions in `LeanChat.Trust.FFI` are opaque: Lean's logic knows nothing about them. This
module states, as plain `Prop`s, the functional properties our code relies on.
* These are **assumptions, not axioms**. A theorem that needs one takes it as an explicit hypothesis
  (usually the bundle `Primitives`), so `#print axioms` stays clean, and every dependency on the C code is
  visible in the theorem's statement.
* Each contract is checked at run time by `Test/Unit/Contracts.lean` on random inputs, and the
  primitives themselves by the official vectors in `Test/Vectors/`.
* These are *functional* contracts: correct outputs on correct inputs. They say nothing about security,
  which is the Dolev–Yao assumption (`LeanChat.Trust.DolevYao`, Stage 30).

`trust-report` lists every `Prop`-valued definition or structure declared under `LeanChat.Trust`
(`ValidAesKey` is an `abbrev`, a helper, and is not listed).
-/

namespace LeanChat.Trust.Contracts

open FFI

/-- A valid AES key: 16, 24 or 32 bytes (AES-128/192/256). -/
abbrev ValidAesKey (key : ByteArray) : Prop := key.size = 16 ∨ key.size = 24 ∨ key.size = 32

instance : DecidablePred ValidAesKey := fun _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- The X25519 base point, u = 9 (RFC 7748 §4.1), little-endian. -/
def x25519BasePoint : ByteArray :=
  ⟨#[9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

theorem x25519BasePoint_size : x25519BasePoint.size = 32 := rfl

/-- The hash functions produce digests of their specified lengths. -/
def HashSizes : Prop :=
  ∀ d, (sha1 d).size = 20 ∧ (sha256 d).size = 32 ∧ (sha512 d).size = 64

/-- AES maps a 16-byte block to a 16-byte block, under any valid key. -/
def AesSizes : Prop :=
  ∀ k b, ValidAesKey k → b.size = 16 →
    (aesEncryptBlock k b).size = 16 ∧ (aesDecryptBlock k b).size = 16

/-- AES decryption and encryption are inverse permutations of 16-byte blocks. -/
def AesInverse : Prop :=
  ∀ k b, ValidAesKey k → b.size = 16 →
    aesDecryptBlock k (aesEncryptBlock k b) = b ∧ aesEncryptBlock k (aesDecryptBlock k b) = b

/-- X25519 maps 32-byte inputs to a 32-byte output. -/
def X25519Size : Prop :=
  ∀ s p, s.size = 32 → p.size = 32 → (x25519 s p).size = 32

/-- Diffie–Hellman agreement: `X25519(a, X25519(b, 9)) = X25519(b, X25519(a, 9))`. -/
def X25519Agree : Prop :=
  ∀ a b, a.size = 32 → b.size = 32 →
    x25519 a (x25519 b x25519BasePoint) = x25519 b (x25519 a x25519BasePoint)

/-- Ed25519 public keys are 32 bytes, signatures 64 bytes. -/
def Ed25519Sizes : Prop :=
  ∀ seed m, seed.size = 32 → (ed25519PublicKey seed).size = 32 ∧ (ed25519Sign seed m).size = 64

/-- Ed25519 correctness: an honestly made signature verifies under the matching public key. -/
def Ed25519Correct : Prop :=
  ∀ seed m, seed.size = 32 → ed25519Verify (ed25519PublicKey seed) m (ed25519Sign seed m) = true

/-- All functional contracts of the C primitives, bundled for use as one hypothesis. -/
structure Primitives : Prop where
  hashSizes : HashSizes
  aesSizes : AesSizes
  aesInverse : AesInverse
  x25519Size : X25519Size
  x25519Agree : X25519Agree
  ed25519Sizes : Ed25519Sizes
  ed25519Correct : Ed25519Correct

end LeanChat.Trust.Contracts
