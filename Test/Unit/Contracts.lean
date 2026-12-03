import LeanChat.Trust.Contracts
import LeanChat.Crypto.Random
import Test.Framework
import Test.Util

/-!
Run-time checks of the C side.

* **Contracts:** each property in `LeanChat.Trust.Contracts` is checked on many pseudo-random inputs. The
  check names match the contract names, so a failure points at the assumption that is wrong.
* **The C side's own checks:** wrong input lengths give an empty result (or `false`), never a crash.
* **Borrowing:** inputs are not modified. This matters for Ed25519, because Monocypher wipes its
  seed argument, so the shim must pass it a copy.
* **OS randomness:** sizes, distinct outputs, rough bit balance, the size limit.
-/

namespace LeanChat.Test.Unit.Contracts
open LeanChat LeanChat.Test LeanChat.Trust

/-- Number of random samples per contract. -/
def samples : Nat := 50

def contractsSuite : Suite := .mk "contracts" do
  let mut hashSizes := true
  let mut aesSizes := true
  let mut aesInverse := true
  let mut x25519Size := true
  let mut x25519Agree := true
  let mut ed25519Sizes := true
  let mut ed25519Correct := true
  for i in [0:samples] do
    let data := pseudoRandomBytes (1000 + i) (i * 7)
    hashSizes := hashSizes && (FFI.sha1 data).size == 20 && (FFI.sha256 data).size == 32 &&
      (FFI.sha512 data).size == 64
    for keyLen in [16, 24, 32] do
      let k := pseudoRandomBytes (2000 + i) keyLen
      let b := pseudoRandomBytes (3000 + i) 16
      let e := FFI.aesEncryptBlock k b
      let d := FFI.aesDecryptBlock k b
      aesSizes := aesSizes && e.size == 16 && d.size == 16
      aesInverse := aesInverse && bytesList (FFI.aesDecryptBlock k e) == bytesList b &&
        bytesList (FFI.aesEncryptBlock k d) == bytesList b
    let a := pseudoRandomBytes (4000 + i) 32
    let b := pseudoRandomBytes (5000 + i) 32
    let base := Contracts.x25519BasePoint
    x25519Size := x25519Size && (FFI.x25519 a b).size == 32
    x25519Agree := x25519Agree &&
      bytesList (FFI.x25519 a (FFI.x25519 b base)) == bytesList (FFI.x25519 b (FFI.x25519 a base))
    let seed := pseudoRandomBytes (6000 + i) 32
    let msg := pseudoRandomBytes (7000 + i) (i * 13)
    let pk := FFI.ed25519PublicKey seed
    let sig := FFI.ed25519Sign seed msg
    ed25519Sizes := ed25519Sizes && pk.size == 32 && sig.size == 64
    ed25519Correct := ed25519Correct && FFI.ed25519Verify pk msg sig
  check "HashSizes" hashSizes
  check "AesSizes" aesSizes
  check "AesInverse" aesInverse
  check "X25519Size" x25519Size
  check "X25519Agree" x25519Agree
  check "Ed25519Sizes" ed25519Sizes
  check "Ed25519Correct" ed25519Correct

def cGuardsSuite : Suite := .mk "c-guards" do
  let r (n : Nat) := pseudoRandomBytes 9 n
  checkEq "aes encrypt, 15-byte key → empty" (FFI.aesEncryptBlock (r 15) (r 16)).size 0
  checkEq "aes encrypt, 17-byte block → empty" (FFI.aesEncryptBlock (r 16) (r 17)).size 0
  checkEq "aes decrypt, 0-byte key → empty" (FFI.aesDecryptBlock (r 0) (r 16)).size 0
  checkEq "x25519, 31-byte scalar → empty" (FFI.x25519 (r 31) (r 32)).size 0
  checkEq "x25519, 33-byte point → empty" (FFI.x25519 (r 32) (r 33)).size 0
  checkEq "ed25519 public key, 31-byte seed → empty" (FFI.ed25519PublicKey (r 31)).size 0
  checkEq "ed25519 sign, 33-byte seed → empty" (FFI.ed25519Sign (r 33) (r 5)).size 0
  check "ed25519 verify, 31-byte key → false" (!FFI.ed25519Verify (r 31) (r 5) (r 64))
  check "ed25519 verify, 63-byte signature → false" (!FFI.ed25519Verify (r 32) (r 5) (r 63))

/--
The expected contents of `pseudoRandomBytes seed n`, computed by a *different* expression (a prefix of a
longer draw from the same generator). That keeps the compiler from sharing it with the input object
under test. An unused or shared snapshot could hide a write by the C code.
-/
def expectedBytes (seed n : Nat) : List UInt8 := (bytesList (pseudoRandomBytes seed (n + 1))).take n

def borrowingSuite : Suite := .mk "borrowing" do
  -- Each result is used in a check, so the C call really happens before the inputs are inspected.
  let seed := pseudoRandomBytes 21 32
  checkEq "ed25519 sign ran" (FFI.ed25519Sign seed (ascii "msg")).size 64
  checkEq "ed25519 public key ran" (FFI.ed25519PublicKey seed).size 32
  checkEq "ed25519 seed is not wiped (the shim passes Monocypher a copy)"
    (bytesList seed) (expectedBytes 21 32)
  let k := pseudoRandomBytes 22 32
  let b := pseudoRandomBytes 23 16
  checkEq "aes encrypt ran" (FFI.aesEncryptBlock k b).size 16
  checkEq "aes decrypt ran" (FFI.aesDecryptBlock k b).size 16
  check "aes key and block are not modified"
    (bytesList k == expectedBytes 22 32 && bytesList b == expectedBytes 23 16)
  let s := pseudoRandomBytes 24 32
  let p := pseudoRandomBytes 25 32
  checkEq "x25519 ran" (FFI.x25519 s p).size 32
  check "x25519 inputs are not modified"
    (bytesList s == expectedBytes 24 32 && bytesList p == expectedBytes 25 32)

/-- Fraction of 1 bits, in percent. -/
def onesPercent (b : ByteArray) : Nat := Id.run do
  let mut ones := 0
  for x in b.data do
    for i in [0:8] do
      if (x >>> i.toUInt8) &&& 1 == 1 then ones := ones + 1
  return ones * 100 / (b.size * 8)

def randomSuite : Suite := .mk "random" do
  checkEq "0 bytes" (← Crypto.Random.bytes 0).size 0
  checkEq "32 bytes" (← Crypto.Random.bytes 32).size 32
  checkEq "1000 bytes (several OS calls)" (← Crypto.Random.bytes 1000).size 1000
  let a ← Crypto.Random.bytes 32
  let b ← Crypto.Random.bytes 32
  check "two draws differ" (bytesList a != bytesList b)
  let big ← Crypto.Random.bytes 65536
  let pct := onesPercent big
  check s!"bit balance of 64 KiB ({pct}% ones)" (49 ≤ pct && pct ≤ 50)
  checkThrows "more than 1 MiB is refused" (Crypto.Random.bytes (2 ^ 20 + 1))
  let n ← Crypto.Random.bytesN 16
  checkEq "bytesN" n.val.size 16

end LeanChat.Test.Unit.Contracts
