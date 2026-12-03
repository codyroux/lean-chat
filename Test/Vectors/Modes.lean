import LeanChat.Crypto.Cfb
import LeanChat.Crypto.KeyWrap
import LeanChat.Util.Hex
import Test.Framework
import Test.Util
import Test.Vectors.KeyWrapData

/-!
Tests for the block-cipher modes written in Lean (Stage 5).

* CFB-128: NIST SP 800-38A F.3.13 (AES-128) and F.3.17 (AES-256), and a 37-byte message, which
  exercises the final partial block. Expected values were checked with `openssl enc -aes-*-cfb`.
  Also roundtrips of every length up to 100, and the OpenPGP SEIPDv1 framing.
* AES Key Wrap: RFC 3394 §4.1–4.6 (extracted from the RFC text into `KeyWrapData.lean`), rejection of
  tampered or truncated input and of wrong keys, PKCS#5 padding.
-/

namespace LeanChat.Test.Vectors.Modes
open LeanChat LeanChat.Test LeanChat.Crypto

/-- Test-only default key, needed by `get!`. Deliberately not an instance in the library: library code
    must never silently fall back to a known key. -/
local instance : Inhabited Aes.Key :=
  ⟨⟨⟨Array.replicate 16 0⟩, Or.inl (by simp [ByteArray.size])⟩⟩

def key! (hex : String) : Aes.Key := (Aes.Key.ofBytes? (Hex.decode! hex)).get!
def block! (hex : String) : Aes.Block := (BytesN.ofBytes? (Hex.decode! hex)).getD (BytesN.zero 16)
def hexOpt (r : Option ByteArray) : Option String := r.map Hex.encode

/-- SP 800-38A plaintext (four blocks). -/
def sp800Plain := "6bc1bee22e409f96e93d7e117393172aae2d8a571e03ac9c9eb76fac45af8e5130c81c46a35ce411e5fbc1191a0a52eff69f2445df4f9b17ad2b417be66c3710"

/-- (name, key, iv, plaintext, ciphertext). -/
def cfbVectors : List (String × String × String × String × String) := [
  ("SP 800-38A F.3.13 CFB128-AES128", "2b7e151628aed2a6abf7158809cf4f3c", "000102030405060708090a0b0c0d0e0f",
    sp800Plain,
    "3b3fd92eb72dad20333449f8e83cfb4ac8a64537a0b3a93fcde3cdad9f1ce58b26751f67a3cbb140b1808cf187a4f4dfc04b05357c5d1c0eeac4c66f9ff7f2e6"),
  ("SP 800-38A F.3.17 CFB128-AES256",
    "603deb1015ca71be2b73aef0857d77811f352c073b6108d72d9810a30914dff4", "000102030405060708090a0b0c0d0e0f",
    sp800Plain,
    "dc7e84bfda79164b7ecd8486985d386039ffed143b28b1c832113c6331e5407bdf10132415e54b92a13ed0a8267ae2f975a385741ab9cef82031623d55b1e471"),
  ("37 bytes, partial final block (openssl)",
    "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f", "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf",
    "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f2021222324",
    "dc9e03fe72bd7a0a0742e28e0706e2ef100133a3c65509549dd8c4d4b961e522a4678a3ac8")
]

def cfbSuite : Suite := .mk "cfb" do
  for (name, k, iv, pt, ct) in cfbVectors do
    checkEq s!"{name}: encrypt" (hexOpt (Cfb.encrypt (key! k) (block! iv) (Hex.decode! pt))) (some ct)
    checkEq s!"{name}: decrypt" (hexOpt (Cfb.decrypt (key! k) (block! iv) (Hex.decode! ct))) (some pt)
  -- Roundtrips at every length, including the empty message and partial blocks.
  let k := key! "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
  let iv := block! "a0a1a2a3a4a5a6a7a8a9aaabacadaeaf"
  let mut ok := true
  for len in [0:101] do
    let p := pseudoRandomBytes (100 + len) len
    match Cfb.encrypt k iv p with
    | some c => ok := ok && c.size == len && (Cfb.decrypt k iv c).map bytesList == some (bytesList p)
    | none => ok := false
  check "roundtrip and length preservation, lengths 0..100" ok
  -- CFB is malleable: flipping a ciphertext bit flips the same plaintext bit and garbles the next block.
  -- This is why SEIPD needs the MDC (Stage 11).
  let p := pseudoRandomBytes 7 48
  let c := (Cfb.encrypt k iv p).get!
  let p' := (Cfb.decrypt k iv (c.set! 3 (c[3]! ^^^ 0x80))).get!
  check "bit flip in block 1 flips the same plaintext bit" (p'[3]! == (p[3]! ^^^ 0x80))
  check "bit flip in block 1 garbles block 2" (bytesList (p'.extract 16 32) != bytesList (p.extract 16 32))
  check "bit flip in block 1 leaves block 3 intact" (bytesList (p'.extract 32 48) == bytesList (p.extract 32 48))

def openpgpCfbSuite : Suite := .mk "cfb-openpgp" do
  let k := key! "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
  let r := block! "f0e1d2c3b4a5968778695a4b3c2d1e0f"
  let data := Bytes.toList (ascii "OpenPGP SEIPDv1 framing")
  match Cfb.openpgpEncrypt k r data with
  | none => check "encrypts" false
  | some c =>
    checkEq "ciphertext length = 18 + data" c.length (18 + data.length)
    checkEq "decrypts to the data" (Cfb.openpgpDecrypt k c) (some data)
    -- The framing is plain CFB with a zero IV over prefix ‖ last two prefix bytes ‖ data.
    let raw := (Cfb.decryptList k Cfb.zeroIv c).get!
    checkEq "prefix is the random block" (raw.take 16) (Bytes.toList r.val)
    checkEq "bytes 17-18 repeat bytes 15-16" (raw.extract 16 18) ((Bytes.toList r.val).extract 14 16)
  checkEq "too short to hold the prefix → rejected" (Cfb.openpgpDecrypt k (List.replicate 17 0)) none

/-- Hex of the `n`-byte list. -/
def kwSuite : Suite := .mk "aes-keywrap" do
  for (title, kek, data, ct) in KeyWrapData.rfc3394 do
    let sec := title.take 3
    checkEq s!"RFC 3394 {sec}: wrap" (hexOpt (KeyWrap.wrap (key! kek) (Hex.decode! data))) (some ct)
    checkEq s!"RFC 3394 {sec}: unwrap" (hexOpt (KeyWrap.unwrap (key! kek) (Hex.decode! ct))) (some data)
  -- Integrity: any single-byte change, truncation, extension, or a wrong key is rejected.
  let (_, kek, data, ct) := KeyWrapData.rfc3394[5]!
  let c := Hex.decode! ct
  let mut allRejected := true
  for i in [0:c.size] do
    allRejected := allRejected && (KeyWrap.unwrap (key! kek) (c.set! i (c[i]! ^^^ 1))).isNone
  check "every single-byte change is rejected" allRejected
  check "truncated by 8 bytes → rejected" (KeyWrap.unwrap (key! kek) (c.extract 0 (c.size - 8))).isNone
  check "extended by 8 bytes → rejected" (KeyWrap.unwrap (key! kek) (c ++ pseudoRandomBytes 1 8)).isNone
  check "not a multiple of 8 → rejected" (KeyWrap.unwrap (key! kek) (c.extract 0 (c.size - 1))).isNone
  let otherKek := key! "ff0102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f"
  check "wrong key → rejected" (KeyWrap.unwrap otherKek c).isNone
  check "8 bytes of key data is too short to wrap" (KeyWrap.wrap (key! kek) (Hex.decode! "0011223344556677")).isNone
  check "key data not a multiple of 8 → not wrapped" (KeyWrap.wrap (key! kek) (Hex.decode! data |>.push 0)).isNone

def pkcs5Suite : Suite := .mk "pkcs5" do
  -- OpenPGP ECDH with AES-256: algorithm id ‖ 32-byte key ‖ 2-byte checksum = 35 bytes → 5 padding bytes.
  let m := Bytes.toList (pseudoRandomBytes 3 35)
  let padded := KeyWrap.pkcs5Pad m
  checkEq "35 bytes pad to 40" padded.length 40
  checkEq "padding bytes are 05" (padded.drop 35) (List.replicate 5 5)
  checkEq "a multiple of 8 gets a full block of 08" (KeyWrap.pkcs5Pad (List.replicate 16 0)).length 24
  let mut ok := true
  for len in [0:40] do
    let l := Bytes.toList (pseudoRandomBytes len len)
    ok := ok && KeyWrap.pkcs5Unpad (KeyWrap.pkcs5Pad l) == some l
  check "unpad ∘ pad = id, lengths 0..39" ok
  checkEq "padding byte 0 → rejected" (KeyWrap.pkcs5Unpad [1, 2, 3, 0]) none
  checkEq "padding byte 9 → rejected" (KeyWrap.pkcs5Unpad ((List.replicate 16 9))) none
  checkEq "inconsistent padding bytes → rejected" (KeyWrap.pkcs5Unpad [7, 7, 3, 2, 3, 3]) none
  checkEq "padding longer than input → rejected" (KeyWrap.pkcs5Unpad [4, 4, 4]) none
  checkEq "empty → rejected" (KeyWrap.pkcs5Unpad []) none

end LeanChat.Test.Vectors.Modes
