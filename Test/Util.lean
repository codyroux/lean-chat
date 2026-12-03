import LeanChat.Util.Bytes

/-! Shared helpers for test suites. -/

namespace LeanChat.Test

/-- Deterministic pseudo-random bytes (a 64-bit LCG): reproducible "random" test inputs. -/
def pseudoRandomBytes (seed len : Nat) : ByteArray := Id.run do
  let mut s : UInt64 := seed.toUInt64 * 6364136223846793005 + 1442695040888963407
  let mut out := ByteArray.emptyWithCapacity len
  for _ in [0:len] do
    s := s * 6364136223846793005 + 1442695040888963407
    out := out.push (s >>> 56).toUInt8
  return out

/-- The ASCII/UTF-8 bytes of a string literal. -/
def ascii (s : String) : ByteArray := Bytes.ofString s

/-- Path of a test fixture, relative to the package root (where `lake test` runs). -/
def fixture (rel : String) : System.FilePath := "Test" / "Fixtures" / rel

/-- Bytes as a list, for readable `checkEq` failure messages. -/
def bytesList (b : ByteArray) : List UInt8 := Bytes.toList b

end LeanChat.Test
