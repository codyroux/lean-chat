import LeanChat.Trust.FFI

/-!
# Hash functions

Typed wrappers around the hash primitives in `LeanChat.Trust.FFI`. The rest of the code base calls these,
never the FFI declarations directly.

Stage 4 adds SHA-1 and SHA-512, and states their output lengths as contracts
(`LeanChat.Trust.Contracts`).
-/

namespace LeanChat.Crypto.Hash

/-- Output length of SHA-256, in bytes. -/
def sha256Size : Nat := 32

/-- SHA-256 (FIPS 180-4). -/
@[inline] def sha256 (data : ByteArray) : ByteArray := Trust.FFI.sha256 data

end LeanChat.Crypto.Hash
