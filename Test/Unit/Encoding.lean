import LeanChat.Util.Hex
import LeanChat.Util.Base64
import LeanChat.Util.BigEndian
import LeanChat.Util.Crc24
import Test.Framework
import Test.Util

/-! Tests for the byte encodings: known-answer vectors, rejection of malformed input, roundtrips. -/

namespace LeanChat.Test.Unit.Encoding
open LeanChat LeanChat.Test

/-- RFC 4648 §10 test vectors: (input, base64, base16). -/
def rfc4648 : List (String × String × String) := [
  ("",       "",         ""),
  ("f",      "Zg==",     "66"),
  ("fo",     "Zm8=",     "666f"),
  ("foo",    "Zm9v",     "666f6f"),
  ("foob",   "Zm9vYg==", "666f6f62"),
  ("fooba",  "Zm9vYmE=", "666f6f6261"),
  ("foobar", "Zm9vYmFy", "666f6f626172")
]

def base64Suite : Suite := .mk "base64" do
  for (input, b64, _) in rfc4648 do
    checkEq s!"encode {repr input}" (Base64.encode (ascii input)) b64
    checkEq s!"decode {repr b64}" ((Base64.decode b64).map bytesList) (some (bytesList (ascii input)))
  checkEq "all 256 byte values"
    (Base64.encode (Bytes.ofList ((List.range 256).map (·.toUInt8)))).length 344
  -- Malformed or non-canonical input is rejected.
  for bad in ["Zg", "Zg=", "Z", "Zm9vY", "Zh==", "Zm9=", "Zg==Zg==", "Zm9v\n", "Zm 9v", "Z===",
              "====", "=Zg=", "Zm9v!A==", "Zm9vYg=a"] do
    check s!"rejects {repr bad}" (Base64.decode bad).isNone
  -- Roundtrips on pseudo-random data of every length up to 100.
  let mut ok := true
  for len in [0:101] do
    let b := pseudoRandomBytes len len
    ok := ok && (Base64.decode (Base64.encode b)).map bytesList == some (bytesList b)
  check "roundtrip on lengths 0..100" ok

def hexSuite : Suite := .mk "hex" do
  for (input, _, b16) in rfc4648 do
    checkEq s!"encode {repr input}" (Hex.encode (ascii input)) b16
  checkEq "decode uppercase" ((Hex.decode "666F6F626172").map bytesList) (some (bytesList (ascii "foobar")))
  checkEq "decode mixed case" ((Hex.decode "DeadBEEF").map bytesList) (some [0xde, 0xad, 0xbe, 0xef])
  for bad in ["6", "666", "6g", "0x66", "66 6f", " 66"] do
    check s!"rejects {repr bad}" (Hex.decode bad).isNone
  checkEq "decodeLoose skips whitespace" ((Hex.decodeLoose "66 6f\n 6f").map bytesList)
    (some (bytesList (ascii "foo")))
  let b := pseudoRandomBytes 7 300
  checkEq "roundtrip 300 bytes" ((Hex.decode (Hex.encode b)).map bytesList) (some (bytesList b))

def bigEndianSuite : Suite := .mk "big-endian" do
  checkEq "encode 4 0x01020304" (bytesList (BigEndian.encode 4 0x01020304)) [1, 2, 3, 4]
  checkEq "encode 2 0x0102" (bytesList (BigEndian.encode 2 0x0102)) [1, 2]
  checkEq "encode 0" (bytesList (BigEndian.encode 0 5)) []
  checkEq "encode truncates high bytes" (bytesList (BigEndian.encode 1 0x1FF)) [0xff]
  checkEq "decode" (BigEndian.decode (Bytes.ofList [0xde, 0xad, 0xbe, 0xef])) 0xdeadbeef
  checkEq "u16" (bytesList (BigEndian.u16 0xABCD)) [0xab, 0xcd]
  checkEq "u32" (bytesList (BigEndian.u32 0x01020304)) [1, 2, 3, 4]
  checkEq "u64" (bytesList (BigEndian.u64 0x0102030405060708)) [1, 2, 3, 4, 5, 6, 7, 8]
  let b := Bytes.ofList [9, 1, 2, 3, 4]
  checkEq "read? in range" (BigEndian.read? b 1 4) (some 0x01020304)
  checkEq "read? out of range" (BigEndian.read? b 2 4) none

def crc24Suite : Suite := .mk "crc24" do
  checkEq "empty input gives the initial value" (Crc24.compute .empty) 0xB704CE
  checkEq "check value of \"123456789\"" (Crc24.compute (ascii "123456789")) 0x21CF02
  check "stays within 24 bits" ((Crc24.compute (pseudoRandomBytes 3 1000)) < 0x1000000)

def ctEqSuite : Suite := .mk "ctEq" do
  let a := pseudoRandomBytes 11 64
  let differAt (i : Nat) : ByteArray := a.set! i (a[i]! ^^^ 1)
  check "equal arrays" (Bytes.ctEq a (Bytes.ofList (bytesList a)))
  check "empty arrays" (Bytes.ctEq .empty .empty)
  check "differ in first byte" (!Bytes.ctEq a (differAt 0))
  check "differ in last byte" (!Bytes.ctEq a (differAt 63))
  check "different lengths" (!Bytes.ctEq a (a.extract 0 63))

end LeanChat.Test.Unit.Encoding
