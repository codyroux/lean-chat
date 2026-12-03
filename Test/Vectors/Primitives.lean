import LeanChat.Crypto.Hash
import LeanChat.Crypto.Aes
import LeanChat.Crypto.Curve25519
import LeanChat.Util.Hex
import Test.Framework
import Test.Util
import Test.Vectors.RfcData

/-!
Known-answer tests for the primitives bound in Stage 4:
* SHA-1 and SHA-512: FIPS 180-4 example messages (expected values cross-checked with `sha1sum`/`sha512sum`);
* AES-128/192/256: FIPS 197 Appendix C.1–C.3 (cross-checked with `openssl enc -aes-*-ecb`);
* X25519: RFC 7748 §5.2 (two vectors, 1 and 1,000 iterations) and §6.1 (Diffie–Hellman);
* Ed25519: RFC 8032 §7.1 (all five vectors), extracted from the RFC text into `RfcData.lean`.
-/

namespace LeanChat.Test.Vectors.Primitives
open LeanChat LeanChat.Test LeanChat.Crypto
open LeanChat.Test.Vectors.RfcData (ed25519 x25519 x25519Iter1 x25519Iter1000)

def m448 := "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"
def m896 := "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu"
def millionA : ByteArray := ⟨Array.replicate 1000000 (97 : UInt8)⟩

def hashSuite : Suite := .mk "sha1/sha512" do
  let sha1Vectors : List (String × ByteArray × String) := [
    ("empty", .empty, "da39a3ee5e6b4b0d3255bfef95601890afd80709"),
    ("abc", ascii "abc", "a9993e364706816aba3e25717850c26c9cd0d89d"),
    ("448-bit", ascii m448, "84983e441c3bd26ebaae4aa1f95129e5e54670f1"),
    ("896-bit", ascii m896, "a49b2446a02c645bf419f995b67091253a04a259"),
    ("million a", millionA, "34aa973cd4c4daa4f61eeb2bdbad27316534016f")]
  for (name, msg, expected) in sha1Vectors do
    checkEq s!"sha1 {name}" (Hex.encode (Hash.sha1 msg)) expected
  let sha512Vectors : List (String × ByteArray × String) := [
    ("empty", .empty, "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"),
    ("abc", ascii "abc", "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"),
    ("448-bit", ascii m448, "204a8fc6dda82f0a0ced7beb8e08a41657c16ef468b228a8279be331a703c33596fd15c13b1b07f9aa1d3bea57789ca031ad85c7a71dd70354ec631238ca3445"),
    ("896-bit", ascii m896, "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909"),
    ("million a", millionA, "e718483d0ce769644e2e42c7bc15b4638e1f98b13b2044285632a803afa973ebde0ff244877ea60a4cb0432ce577c31beb009c5c2c49aa2e4eadb217ad8cc09b")]
  for (name, msg, expected) in sha512Vectors do
    checkEq s!"sha512 {name}" (Hex.encode (Hash.sha512 msg)) expected

/-- FIPS 197 Appendix C: (name, key, ciphertext) for plaintext 00112233...eeff. -/
def aesVectors : List (String × String × String) := [
  ("AES-128 (C.1)", "000102030405060708090a0b0c0d0e0f", "69c4e0d86a7b0430d8cdb78070b4c55a"),
  ("AES-192 (C.2)", "000102030405060708090a0b0c0d0e0f1011121314151617", "dda97ca4864cdfe06eaf70a0ec0d7191"),
  ("AES-256 (C.3)", "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
    "8ea2b7ca516745bfeafc49904b496089")]

def block! (hex : String) : Aes.Block :=
  (BytesN.ofBytes? (Hex.decode! hex)).getD (BytesN.zero 16)

def aesSuite : Suite := .mk "aes" do
  let pt := block! "00112233445566778899aabbccddeeff"
  for (name, keyHex, ctHex) in aesVectors do
    match Aes.Key.ofBytes? (Hex.decode! keyHex) with
    | none => check s!"{name}: key accepted" false
    | some k =>
      checkEq s!"{name} encrypt" ((Aes.encryptBlock k pt).map (Hex.encode ·.val)) (some ctHex)
      checkEq s!"{name} decrypt" ((Aes.decryptBlock k (block! ctHex)).map (Hex.encode ·.val))
        (some "00112233445566778899aabbccddeeff")
  check "15-byte key rejected by the wrapper" (Aes.Key.ofBytes? (pseudoRandomBytes 1 15)).isNone
  check "33-byte key rejected by the wrapper" (Aes.Key.ofBytes? (pseudoRandomBytes 1 33)).isNone

def point! (hex : String) : X25519.Point :=
  (BytesN.ofBytes? (Hex.decode! hex)).getD (BytesN.zero 32)

def hexOpt {n : Nat} (r : Option (BytesN n)) : Option String := r.map (Hex.encode ·.val)

def x25519Suite : Suite := .mk "x25519" do
  for (scalar, u, out) in x25519 do
    checkEq s!"RFC 7748 §5.2 scalar {scalar.take 8}…" (hexOpt (X25519.scalarMult (point! scalar) (point! u)))
      (some out)
  -- Iterated: k ← X25519(k, u), u ← old k, starting from k = u = 9.
  let mut k := X25519.basePoint
  let mut u := X25519.basePoint
  let mut after1 := ""
  for i in [0:1000] do
    match X25519.scalarMult k u with
    | some r => u := k; k := r
    | none => break
    if i == 0 then after1 := Hex.encode k.val
  checkEq "RFC 7748 §5.2 after 1 iteration" after1 x25519Iter1
  checkEq "RFC 7748 §5.2 after 1,000 iterations" (Hex.encode k.val) x25519Iter1000
  -- §6.1 Diffie–Hellman.
  let a := point! RfcData.dh_alicePriv
  let b := point! RfcData.dh_bobPriv
  checkEq "RFC 7748 §6.1 Alice's public key" (hexOpt (X25519.publicKey a)) (some RfcData.dh_alicePub)
  checkEq "RFC 7748 §6.1 Bob's public key" (hexOpt (X25519.publicKey b)) (some RfcData.dh_bobPub)
  checkEq "RFC 7748 §6.1 shared secret (Alice)"
    (hexOpt (X25519.sharedSecret a (point! RfcData.dh_bobPub))) (some RfcData.dh_shared)
  checkEq "RFC 7748 §6.1 shared secret (Bob)"
    (hexOpt (X25519.sharedSecret b (point! RfcData.dh_alicePub))) (some RfcData.dh_shared)
  -- u = 0 has small order: the shared secret is all zero and must be rejected.
  check "all-zero shared secret rejected" (X25519.sharedSecret a (BytesN.zero 32)).isNone

def ed25519Suite : Suite := .mk "ed25519" do
  for (name, sk, pk, msg, sig) in ed25519 do
    let seed : Ed25519.Seed := point! sk
    let msgBytes := Hex.decode! msg
    checkEq s!"TEST {name}: public key" (hexOpt (Ed25519.publicKey seed)) (some pk)
    checkEq s!"TEST {name}: signature" (hexOpt (Ed25519.sign seed msgBytes)) (some sig)
    let pkN : Ed25519.PublicKey := point! pk
    let sigN : Ed25519.Signature := (BytesN.ofBytes? (Hex.decode! sig)).getD (BytesN.zero 64)
    check s!"TEST {name}: verifies" (Ed25519.verify pkN msgBytes sigN)
    -- Any change to the message, the signature or the key must make verification fail.
    check s!"TEST {name}: other message rejected" (!Ed25519.verify pkN (msgBytes.push 0) sigN)
    let badSig : Ed25519.Signature := ⟨sigN.val.set! 10 (sigN.val[10]! ^^^ 1), by simp [sigN.property]⟩
    check s!"TEST {name}: altered signature rejected" (!Ed25519.verify pkN msgBytes badSig)
    let otherPk : Ed25519.PublicKey := point! RfcData.dh_alicePub
    check s!"TEST {name}: other public key rejected" (!Ed25519.verify otherPk msgBytes sigN)

end LeanChat.Test.Vectors.Primitives
