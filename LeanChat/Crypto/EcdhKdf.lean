import LeanChat.Crypto.Hash
import LeanChat.Crypto.Aes

/-!
# The OpenPGP ECDH key derivation function (RFC 9580 §11.5.1, from RFC 6637 §7)

A one-step KDF (NIST SP 800-56A, single hash block):

```
KEK = Hash(00 00 00 01 ‖ Z ‖ Param)  truncated to the key length of the key-wrap cipher
```

`Z` is the shared secret of the key agreement, and `Param` binds the derived key to its context (curve,
algorithms, recipient fingerprint). `OpenPGP.Pkesk` builds `Param`. One hash block suffices: the hashes
we allow (SHA2-256, SHA2-512) produce at least 32 bytes, the longest AES key.

Written in Lean on top of the hash primitives; it has no state and no secret-dependent branching
beyond the hash itself.
-/

namespace LeanChat.Crypto.EcdhKdf

/-- The derived key material: the first `len` bytes of `hash(00 00 00 01 ‖ z ‖ param)`. -/
def derive (hash : ByteArray → ByteArray) (z param : List UInt8) (len : Nat) : List UInt8 :=
  (Bytes.toList (hash (Bytes.ofList ([0, 0, 0, 1] ++ z ++ param)))).take len

/-- The derived key as an AES key; `none` if the hash was too short for the key length. -/
def deriveAesKey (hash : ByteArray → ByteArray) (z param : List UInt8) (len : Nat) : Option Aes.Key :=
  Aes.Key.ofBytes? (Bytes.ofList (derive hash z param len))

end LeanChat.Crypto.EcdhKdf
