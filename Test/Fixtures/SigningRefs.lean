import LeanChat.Protocol.DevSign

/-!
Fixture for the signing and randomness rules (`Audit.References`, Stage 48): constants that tag
or draw randomness around the allowed paths, and constants that use only the allowed paths. The
test checks each rule, scoped to this module, reports exactly the first.
-/

namespace SigningFixture

open LeanChat LeanChat.OpenPGP LeanChat.Protocol

-- Violations -----------------------------------------------------------------------------------

/-- Tags arbitrary data with the chat tag, around the guard. -/
def badTag (k : SecretKey) (data : List UInt8) : Except String SignedMessage := k.signMessage 0 data

/-- The same through the scheme's `sign`. -/
def badScheme (k : SecretKeyBlock) (data : List UInt8) : Except String SignedMessage :=
  Concrete.scheme.sign k (0 : Nat) data

/-- Signs a rotation notice of its own making. -/
def badRotation (seed : Crypto.Ed25519.Seed) (k : PublicKey) (r : Rotation) : Option SignedMessage :=
  signRotation seed k 0 r

/-- Draws an id from Lean's generator. -/
def badId : IO ByteArray := IO.getRandomBytes 16

def badRand : IO Nat := IO.rand 0 255

-- Accepted -------------------------------------------------------------------------------------

def goodTag (k : SecretKey) (data : List UInt8) : Except String SignedMessage := devSignTagged k 0 data

def goodPlain (k : SecretKey) (data : List UInt8) : Except String SignedMessage := k.signPlain 0 data

def goodRotation (old : SecretKeyBlock) (new : KeyBlock) : Except String SignedMessage := old.rotateTo new 0

def goodId : IO (List UInt8) := Concrete.freshId

/-- A theorem may mention what it is about. -/
theorem goodTheorem (k : SecretKey) (data : List UInt8) (sm : SignedMessage)
    (h : k.signMessage 0 data = .ok sm) : sm.literal.data = data := SecretKey.signMessage_literal h

end SigningFixture
