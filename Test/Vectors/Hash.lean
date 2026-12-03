import LeanChat.Crypto.Hash
import LeanChat.Util.Hex
import Test.Framework
import Test.Util

/-!
Known-answer tests for the hash bindings: FIPS 180-4 example values (NIST "Examples with
Intermediate Values", SHA-256), including a multi-block message and the one-million-'a' message.
-/

namespace LeanChat.Test.Vectors.Hash
open LeanChat LeanChat.Test

/-- (description, message, expected SHA-256 in hex). -/
def sha256Vectors : List (String × ByteArray × String) := [
  ("empty", .empty,
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
  ("\"abc\"", ascii "abc",
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
  ("448-bit message (2 blocks)", ascii "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
  ("896-bit message",
    ascii "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
    "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"),
  ("one million 'a'", ⟨Array.replicate 1000000 (97 : UInt8)⟩,
    "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")
]

def sha256Suite : Suite := .mk "sha256" do
  for (name, msg, expected) in sha256Vectors do
    checkEq name (Hex.encode (Crypto.Hash.sha256 msg)) expected
  let mut sizesOk := true
  for len in [0:130] do
    sizesOk := sizesOk && (Crypto.Hash.sha256 (pseudoRandomBytes len len)).size == Crypto.Hash.sha256Size
  check "output is 32 bytes for every input length 0..129" sizesOk
  -- Inputs are borrowed: the C code must not modify them.
  let input := pseudoRandomBytes 5 100
  let copy := Bytes.ofList (bytesList input)
  discard <| pure (Crypto.Hash.sha256 input)
  check "input is not modified" (bytesList input == bytesList copy)

end LeanChat.Test.Vectors.Hash
