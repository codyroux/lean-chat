import LeanChat.OpenPGP.Key

/-!
# One-pass signature packets (RFC 9580 §5.4)

A signed message starts with a One-Pass Signature packet (tag 4), which tells a streaming reader how
to hash the data that follows before it reaches the signature itself:

```
03                       version 3 (used with v4 signatures)
TT                       signature type
HH                       hash algorithm
16                       public-key algorithm (22, EdDSALegacy, in our profile)
KK × 8                   key ID of the signing key
NN                       1: this is the last one-pass signature before the data; 0: another follows
```

The packet is not signed. `SignedMessage.checkOnePass` requires it to agree with the signature it
announces, and lean-chat supports one signature per message, so the flag must be 1.

Proved:
* `parseOnePass_serialize`: every valid one-pass signature body parses back.
* `serialize_of_parseOnePass`: a parsed body re-encodes to exactly its input.
-/

namespace LeanChat.OpenPGP

open Parser

/-- A version 3 one-pass signature for an EdDSALegacy signature. -/
structure OnePassSig where
  sigType : UInt8
  hashAlgo : UInt8
  /-- The 8-byte key ID of the signing key. -/
  keyId : List UInt8
  /-- The "nested" flag: `true` (1) if no other one-pass signature follows. -/
  last : Bool
  deriving Repr, DecidableEq, Inhabited

def OnePassSig.serialize (o : OnePassSig) : List UInt8 :=
  [3, o.sigType, o.hashAlgo, algoEdDsaLegacy] ++ o.keyId ++ [if o.last then 1 else 0]

def OnePassSig.Valid (o : OnePassSig) : Prop := o.keyId.length = 8

def onePassBody : Parser OnePassSig := do
  let v ← byte
  if v ≠ 3 then fail s!"unsupported one-pass signature version {v.toNat} (lean-chat supports version 3)"
  let sigType ← byte
  let hashAlgo ← byte
  let pubAlgo ← byte
  if pubAlgo ≠ algoEdDsaLegacy then
    fail s!"unsupported signature algorithm {pubAlgo.toNat} (lean-chat supports 22 EdDSALegacy)"
  let keyId ← bytes 8
  let flag ← byte
  if flag > 1 then fail s!"one-pass signature flag {flag.toNat} is neither 0 nor 1"
  return { sigType, hashAlgo, keyId, last := flag == 1 }

/-- Parse a one-pass signature packet body (all of it). -/
def parseOnePass (body : List UInt8) : Except ParseError OnePassSig :=
  match Parser.run onePassBody body with
  | .ok o => if o.serialize = body then .ok o else .error ⟨0, "one-pass signature encoding is not canonical"⟩
  | .error e => .error e

theorem onePassBody_serialize (o : OnePassSig) (hv : o.Valid) (pos : Nat) :
    onePassBody ⟨o.serialize, pos⟩ = .ok (o, ⟨[], pos + 13⟩) := by
  obtain ⟨sigType, hashAlgo, keyId, last⟩ := o
  unfold OnePassSig.Valid at hv
  cases last <;>
  simp [onePassBody, OnePassSig.serialize, bind_apply, byte_cons, algoEdDsaLegacy,
    bytes_append' 8 _ _ _ hv, pure_apply, show pos + 1 + 1 + 1 + 1 + 8 + 1 = pos + 13 by omega]

/-- Every valid one-pass signature body parses back. -/
theorem parseOnePass_serialize (o : OnePassSig) (hv : o.Valid) : parseOnePass o.serialize = .ok o := by
  simp [parseOnePass, Parser.run, onePassBody_serialize o hv]

/-- A parsed one-pass signature body re-encodes to exactly its input. -/
theorem serialize_of_parseOnePass {body : List UInt8} {o : OnePassSig} (h : parseOnePass body = .ok o) :
    o.serialize = body := by
  unfold parseOnePass at h
  split at h
  · split at h
    · rename_i he; cases h; exact he
    · cases h
  · cases h

end LeanChat.OpenPGP
