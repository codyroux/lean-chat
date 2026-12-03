import LeanChat.Trust.FFI
import LeanChat.Util.Bytes

/-!
# Randomness

All randomness in lean-chat comes from here, and so from the OS CSPRNG via `Trust.FFI.randomBytes`.
Never use `IO.getRandomBytes` or `IO.rand`: Lean does not guarantee they are cryptographically secure.

That the bytes are fresh and unpredictable is an assumption about the operating system. In the formal
model it appears as freshness of generated keys and nonces (`Environment.rngFresh`, Stage 25).
-/

namespace LeanChat.Crypto.Random

/-- Largest single request (matches the C side's limit). -/
def maxRequest : Nat := 2 ^ 20

/-- `n` random bytes from the OS CSPRNG. Throws if `n > maxRequest` or the OS source fails. -/
def bytes (n : Nat) : IO ByteArray := do
  if n > maxRequest then throw (IO.userError s!"Random.bytes: {n} bytes requested, at most {maxRequest}")
  let b ← Trust.FFI.randomBytes n.toUSize
  if b.size != n then throw (IO.userError "Random.bytes: wrong number of bytes from the OS")
  return b

/-- Exactly `n` random bytes, as a fixed-size value. -/
def bytesN (n : Nat) : IO (BytesN n) := do
  let b ← bytes n
  match BytesN.ofBytes? b with
  | some r => return r
  | none => throw (IO.userError "Random.bytesN: wrong number of bytes")

end LeanChat.Crypto.Random
