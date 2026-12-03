import LeanChat.Trust.FFI

/-!
# Hash functions

Typed wrappers around the hash primitives in `LeanChat.Trust.FFI`. The rest of the code base calls these,
never the FFI declarations directly.

The digests are plain `ByteArray`s. Their lengths are the contract `Trust.Contracts.HashSizes`. Callers
that need a fixed size (fingerprints, KDF output) check it, so a wrong length could only make parsing or
comparison fail.
-/

namespace LeanChat.Crypto.Hash

def sha1Size : Nat := 20
def sha256Size : Nat := 32
def sha512Size : Nat := 64

/-- SHA-1 (FIPS 180-4). Used by OpenPGP v4 only for key fingerprints and the SEIPDv1 MDC. -/
@[inline] def sha1 (data : ByteArray) : ByteArray := Trust.FFI.sha1 data

/-- SHA-256 (FIPS 180-4). -/
@[inline] def sha256 (data : ByteArray) : ByteArray := Trust.FFI.sha256 data

/-- SHA-512 (FIPS 180-4). -/
@[inline] def sha512 (data : ByteArray) : ByteArray := Trust.FFI.sha512 data

end LeanChat.Crypto.Hash
