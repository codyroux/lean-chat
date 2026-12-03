import LeanChat.Trust.Contracts
import LeanChat.Util.Bytes

/-!
# AES block cipher

Typed wrappers around the AES block primitive. Preconditions are enforced by the types: `Key` holds a
valid key length, and `Block` is exactly 16 bytes.

The results are `Option Block`. A `none` would mean the C side broke its size contract. Callers then fail
rather than continue with malformed data. Under the contracts (`Trust.Contracts.Primitives`), the results
are always `some`, and decryption inverts encryption (`decryptBlock_encryptBlock`).

The modes OpenPGP needs (CFB, key wrap) are written in Lean on top of these functions (Stage 5).
-/

namespace LeanChat.Crypto.Aes

open Trust

/-- An AES key of a valid length (16, 24 or 32 bytes). -/
structure Key where
  bytes : ByteArray
  valid : Contracts.ValidAesKey bytes

def Key.ofBytes? (b : ByteArray) : Option Key :=
  if h : Contracts.ValidAesKey b then some ⟨b, h⟩ else none

/-- A 16-byte AES block. -/
abbrev Block := BytesN 16

def blockSize : Nat := 16

/-- Encrypt one block. -/
def encryptBlock (k : Key) (b : Block) : Option Block :=
  BytesN.ofBytes? (FFI.aesEncryptBlock k.bytes b.val)

/-- Decrypt one block. -/
def decryptBlock (k : Key) (b : Block) : Option Block :=
  BytesN.ofBytes? (FFI.aesDecryptBlock k.bytes b.val)

theorem encryptBlock_eq (h : Contracts.Primitives) (k : Key) (b : Block) :
    encryptBlock k b = some ⟨FFI.aesEncryptBlock k.bytes b.val,
      (h.aesSizes k.bytes b.val k.valid b.property).1⟩ :=
  BytesN.ofBytes?_of_size _

theorem decryptBlock_eq (h : Contracts.Primitives) (k : Key) (b : Block) :
    decryptBlock k b = some ⟨FFI.aesDecryptBlock k.bytes b.val,
      (h.aesSizes k.bytes b.val k.valid b.property).2⟩ :=
  BytesN.ofBytes?_of_size _

/-- Decryption inverts encryption. -/
theorem decryptBlock_encryptBlock (h : Contracts.Primitives) (k : Key) (b : Block) :
    (encryptBlock k b).bind (decryptBlock k) = some b := by
  rw [encryptBlock_eq h, Option.bind_some, decryptBlock_eq h]
  congr 1
  exact Subtype.ext (h.aesInverse k.bytes b.val k.valid b.property).1

/-- Encryption inverts decryption (AES is a permutation). -/
theorem encryptBlock_decryptBlock (h : Contracts.Primitives) (k : Key) (b : Block) :
    (decryptBlock k b).bind (encryptBlock k) = some b := by
  rw [decryptBlock_eq h, Option.bind_some, encryptBlock_eq h]
  congr 1
  exact Subtype.ext (h.aesInverse k.bytes b.val k.valid b.property).2

end LeanChat.Crypto.Aes
