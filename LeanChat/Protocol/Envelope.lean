import LeanChat.OpenPGP.Parser
import LeanChat.Util.BigEndian
import LeanChat.Util.Bytes

/-!
# The chat envelope (`docs/PLAN.md` §2.2, version 2 from Stage 31)

What a chat message's literal data holds:

```
"LCv2"                   magic (4 bytes)
fromFpr                  the sender's lean-chat fingerprint (32 bytes, D7)
toFpr                    the recipient's lean-chat fingerprint (32 bytes)
msgId                    a random message id (16 bytes)
seq                      the sender's sequence number for this recipient (8 bytes, big-endian, D8)
timestamp                seconds since 1970 (8 bytes, big-endian)
bodyLen                  length of the body (4 bytes, big-endian)
body                     the message text, UTF-8
```

The envelope is signed (inside the signed message) and then encrypted. The receiver checks
`fromFpr` against the signer and `toFpr` against itself (checks 4 and 5 of §2.2), and `seq` against
the next number it expects from that sender (check 6, D9); `Protocol.Core` does that. The magic
alone does not make a signature a chat signature: that is the chat tag's job (check 3).

Version 1 (`"LCv1"`, without `seq`) is refused: it is not an envelope of this version.

Decoding is strict: all input consumed, the body valid UTF-8, the encoding canonical (it is the only
one).

Proved:
* `decode_encode`: every valid envelope decodes from its encoding.
* `encode_of_decode`: a decoded envelope re-encodes to exactly its input.
* `encode_injective`: distinct valid envelopes have distinct encodings.
-/

namespace LeanChat.Protocol

open LeanChat.OpenPGP LeanChat.OpenPGP.Parser

/-- `"LCv2"`. -/
def magic : List UInt8 := [0x4C, 0x43, 0x76, 0x32]

/-- A chat envelope over any representation of its fields. `Protocol.Core` is generic over it; the
    wire format below is the instance `ByteEnvelope`, and the symbolic model (Stage 25) has its own.
    The sequence number is a `Nat` in both. -/
structure Envelope (Fpr Id Time Body : Type) where
  fromFpr : Fpr
  toFpr : Fpr
  msgId : Id
  /-- The sender's sequence number for this recipient: its n-th message to them has `seq = n`. -/
  seq : Nat
  timestamp : Time
  body : Body
  deriving Repr, DecidableEq, Inhabited

/-- The envelope as it is on the wire: fingerprints, id and body as bytes, the time in seconds. -/
abbrev ByteEnvelope := Envelope (List UInt8) (List UInt8) Nat (List UInt8)

def Envelope.encode (e : ByteEnvelope) : List UInt8 :=
  magic ++ e.fromFpr ++ e.toFpr ++ e.msgId ++ BigEndian.encodeList 8 e.seq ++
    BigEndian.encodeList 8 e.timestamp ++ BigEndian.encodeList 4 e.body.length ++ e.body

/-- Whether bytes are valid UTF-8. -/
def validUtf8 (l : List UInt8) : Bool := (String.fromUTF8? (Bytes.ofList l)).isSome

def Envelope.Valid (e : ByteEnvelope) : Prop :=
  e.fromFpr.length = 32 ∧ e.toFpr.length = 32 ∧ e.msgId.length = 16 ∧ e.seq < 2 ^ 64 ∧
    e.timestamp < 2 ^ 64 ∧ e.body.length < 2 ^ 32 ∧ validUtf8 e.body = true

instance (e : ByteEnvelope) : Decidable e.Valid := by unfold Envelope.Valid; infer_instance

def envelopeBody : Parser ByteEnvelope := do
  let m ← bytes 4
  if m ≠ magic then fail "not a lean-chat envelope of version 2 (wrong magic)"
  let fromFpr ← bytes 32
  let toFpr ← bytes 32
  let msgId ← bytes 16
  let sq ← bytes 8
  let ts ← bytes 8
  let n ← bytes 4
  let body ← bytes (BigEndian.decodeList n)
  if !validUtf8 body then fail "the message body is not valid UTF-8"
  return { fromFpr, toFpr, msgId, seq := BigEndian.decodeList sq, timestamp := BigEndian.decodeList ts,
           body }

/-- Decode an envelope: all of the input, strictly. -/
def Envelope.decode (input : List UInt8) : Except ParseError ByteEnvelope :=
  match Parser.run envelopeBody input with
  | .ok e => if e.encode = input then .ok e else .error ⟨0, "envelope encoding is not canonical"⟩
  | .error e => .error e

/-- The message text. -/
def Envelope.text (e : ByteEnvelope) : String := (String.fromUTF8? (Bytes.ofList e.body)).getD ""

/-! ## Proofs -/

theorem envelopeBody_encode (e : ByteEnvelope) (hv : e.Valid) :
    ∃ pos, envelopeBody ⟨e.encode, 0⟩ = .ok (e, ⟨[], pos⟩) := by
  obtain ⟨hf, ht, hm, hsq, hts, hb, hu⟩ := hv
  have hs8 := BigEndian.length_encodeList 8 e.seq
  have h8 := BigEndian.length_encodeList 8 e.timestamp
  have h4 := BigEndian.length_encodeList 4 e.body.length
  have hds8 := BigEndian.decodeList_encodeList 8 e.seq (by simpa using hsq)
  have hd8 := BigEndian.decodeList_encodeList 8 e.timestamp (by simpa using hts)
  have hd4 := BigEndian.decodeList_encodeList 4 e.body.length (by simpa using hb)
  have hbody : bytes e.body.length ⟨e.body, 0 + 4 + 32 + 32 + 16 + 8 + 8 + 4⟩ =
      .ok (e.body, ⟨[], 0 + 4 + 32 + 32 + 16 + 8 + 8 + 4 + e.body.length⟩) := by
    simpa using bytes_append e.body [] (0 + 4 + 32 + 32 + 16 + 8 + 8 + 4)
  refine ⟨0 + 4 + 32 + 32 + 16 + 8 + 8 + 4 + e.body.length, ?_⟩
  simp only [envelopeBody, Envelope.encode, List.append_assoc, bind_apply,
    bytes_append' 4 magic _ _ rfl, ne_eq, not_true_eq_false, ↓reduceIte,
    bytes_append' 32 _ _ _ hf, bytes_append' 32 _ _ _ ht, bytes_append' 16 _ _ _ hm,
    bytes_append' 8 _ _ _ hs8, bytes_append' 8 _ _ _ h8, bytes_append' 4 _ _ _ h4, hd4, hbody, hu,
    Bool.not_true, Bool.false_eq_true, hds8, hd8, pure_apply]

/-- Every valid envelope decodes from its encoding. -/
theorem decode_encode (e : ByteEnvelope) (hv : e.Valid) : Envelope.decode e.encode = .ok e := by
  obtain ⟨p, h⟩ := envelopeBody_encode e hv
  simp [Envelope.decode, Parser.run, h]

/-- A decoded envelope re-encodes to exactly its input. -/
theorem encode_of_decode {input : List UInt8} {e : ByteEnvelope} (h : Envelope.decode input = .ok e) :
    e.encode = input := by
  unfold Envelope.decode at h
  split at h
  · split at h
    · rename_i he; cases h; exact he
    · cases h
  · cases h

/-- Distinct valid envelopes have distinct encodings. -/
theorem encode_injective {e₁ e₂ : ByteEnvelope} (h₁ : e₁.Valid) (h₂ : e₂.Valid)
    (he : e₁.encode = e₂.encode) : e₁ = e₂ := by
  have d := decode_encode e₁ h₁
  rw [he, decode_encode e₂ h₂] at d
  exact (Except.ok.inj d).symm

end LeanChat.Protocol
