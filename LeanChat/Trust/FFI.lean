/-!
# Foreign function interface — the C trust boundary

**Every `@[extern]` declaration in lean-chat lives in this file**, and nowhere else. `trust-report`
enforces this (see `Audit/TrustBoundary.lean`).

Each declaration below is an `opaque` constant. Inside Lean's logic it is an *arbitrary* function of the
stated type: proofs can assume nothing about it except the properties stated as explicit hypotheses in
`LeanChat.Trust.Contracts`. At run time it calls the named C function in `c/shim/`, which calls the
vendored library.

Conventions (checked by review of `c/shim/`; see `docs/ASSUMPTIONS.md`):
* Inputs are borrowed (`@&`): the C side never frees, retains or modifies them.
* Every C function checks its input lengths and returns an empty array (or `false`) if they are
  wrong, so no input can cause an out-of-bounds memory access. The *meaningful* preconditions are
  stated per declaration. The typed wrappers in `LeanChat.Crypto.*` enforce them statically, and the
  rest of the code base uses only the wrappers.
* Outputs are fresh `ByteArray`s.
* Secret intermediate values are wiped in C before returning.

| Lean | C symbol | Library | Specification |
|---|---|---|---|
| `sha1` | `lc_sha1` | BearSSL 0.6 | FIPS 180-4 |
| `sha256` | `lc_sha256` | BearSSL 0.6 | FIPS 180-4 |
| `sha512` | `lc_sha512` | BearSSL 0.6 | FIPS 180-4 |
| `aesEncryptBlock`, `aesDecryptBlock` | `lc_aes_encrypt_block`, `lc_aes_decrypt_block` | BearSSL 0.6 `aes_ct64` | FIPS 197 |
| `x25519` | `lc_x25519` | Monocypher 4.0.3 | RFC 7748 §5 |
| `ed25519PublicKey`, `ed25519Sign`, `ed25519Verify` | `lc_ed25519_*` | Monocypher 4.0.3 (SHA-512 variant) | RFC 8032 §5.1 |
| `randomBytes` | `lc_random_bytes` | the OS CSPRNG | `BCryptGenRandom` / `getrandom` / `getentropy` |
-/

namespace LeanChat.Trust.FFI

/-! ## Hashes -/

/-- SHA-1 (FIPS 180-4). No preconditions. Output: 20 bytes. C: `lc_sha1`. -/
@[extern "lc_sha1"]
opaque sha1 (data : @& ByteArray) : ByteArray

/-- SHA-256 (FIPS 180-4). No preconditions. Output: 32 bytes. C: `lc_sha256`. -/
@[extern "lc_sha256"]
opaque sha256 (data : @& ByteArray) : ByteArray

/-- SHA-512 (FIPS 180-4). No preconditions. Output: 64 bytes. C: `lc_sha512`. -/
@[extern "lc_sha512"]
opaque sha512 (data : @& ByteArray) : ByteArray

/-! ## AES -/

/--
AES block encryption (FIPS 197) of one 16-byte block.
* Preconditions: `key.size ∈ {16, 24, 32}` (AES-128/192/256), `block.size = 16`.
* Output: 16 bytes (empty if the preconditions fail).
* C: `lc_aes_encrypt_block` → BearSSL `br_aes_ct64_cbcenc_*` on one block with a zero IV.
-/
@[extern "lc_aes_encrypt_block"]
opaque aesEncryptBlock (key block : @& ByteArray) : ByteArray

/--
AES block decryption (FIPS 197) of one 16-byte block. Preconditions and output as `aesEncryptBlock`.
C: `lc_aes_decrypt_block` → BearSSL `br_aes_ct64_cbcdec_*` on one block with a zero IV.
-/
@[extern "lc_aes_decrypt_block"]
opaque aesDecryptBlock (key block : @& ByteArray) : ByteArray

/-! ## Curve25519 -/

/--
X25519 (RFC 7748 §5): the u-coordinate of `[clamp(scalar)] · point`.
* Preconditions: `scalar.size = 32`, `point.size = 32`.
* Output: 32 bytes (empty if the preconditions fail).
* C: `lc_x25519` → Monocypher `crypto_x25519`.
-/
@[extern "lc_x25519"]
opaque x25519 (scalar point : @& ByteArray) : ByteArray

/--
Ed25519 public key (RFC 8032 §5.1.5) of a 32-byte secret seed.
* Preconditions: `seed.size = 32`. Output: 32 bytes (empty if the precondition fails).
* C: `lc_ed25519_public_key` → Monocypher `crypto_ed25519_key_pair` (on a copy of the seed, which it wipes).
-/
@[extern "lc_ed25519_public_key"]
opaque ed25519PublicKey (seed : @& ByteArray) : ByteArray

/--
Ed25519 signature (RFC 8032 §5.1.6) of `message` under the 32-byte secret seed.
* Preconditions: `seed.size = 32`. Output: 64 bytes (empty if the precondition fails).
* C: `lc_ed25519_sign` → Monocypher `crypto_ed25519_key_pair` + `crypto_ed25519_sign`.
-/
@[extern "lc_ed25519_sign"]
opaque ed25519Sign (seed message : @& ByteArray) : ByteArray

/--
Ed25519 verification (RFC 8032 §5.1.7). `true` iff `signature` is a valid signature of `message` under
`publicKey`. Returns `false` unless `publicKey.size = 32` and `signature.size = 64`.
C: `lc_ed25519_verify` → Monocypher `crypto_ed25519_check`.
-/
@[extern "lc_ed25519_verify"]
opaque ed25519Verify (publicKey message signature : @& ByteArray) : Bool

/-! ## Randomness -/

/--
`n` bytes from the operating system's cryptographically secure random number generator
(Windows `BCryptGenRandom`, Linux `getrandom`, macOS `getentropy`).

Used instead of `IO.getRandomBytes`, which Lean documents as not necessarily cryptographically secure.
Fails (as an IO error) if `n > 2^20` or if the OS source fails; never returns partial output.
It is an `IO` action so the compiler can never merge two calls into one.
C: `lc_random_bytes`.
-/
@[extern "lc_random_bytes"]
opaque randomBytes (n : USize) : IO ByteArray

end LeanChat.Trust.FFI
