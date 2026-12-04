import LeanChat.OpenPGP.Packet
import LeanChat.Util.Hex
import LeanChat.Util.Bytes

/-!
# Literal data packets (RFC 9580 §5.9)

The body of a Literal Data packet (tag 11):

```
FF                       format: 'b' (binary), 't' (text) or 'u' (UTF-8 text)
NN  filename             file name, NN bytes (gpg writes "" for standard input)
DD DD DD DD              date (seconds since 1970)
data                     the rest of the body
```

A v4 signature covers only the data, not the format, file name or date (§5.2.4). So lean-chat
never relies on that metadata: our messages write format `b`, an empty file name and the signature's
creation time, and receivers ignore all three. The chat envelope inside the data carries what matters
(`docs/PLAN.md` §2.2).

The other formats RFC 9580 lists (`l`, `1`, `m`) are deprecated or reserved and are rejected.

Proved:
* `parseLiteral_serialize`: every valid literal packet body parses back.
* `serialize_of_parseLiteral`: a parsed body re-encodes to exactly its input.
-/

namespace LeanChat.OpenPGP

open Parser

/-- The formats we accept: `b`, `t`, `u`. -/
def literalFormats : List UInt8 := [0x62, 0x74, 0x75]

/-- A literal data packet. -/
structure Literal where
  format : UInt8
  filename : List UInt8
  date : Nat
  data : List UInt8
  deriving Repr, DecidableEq, Inhabited

def Literal.serialize (l : Literal) : List UInt8 :=
  [l.format, UInt8.ofNat l.filename.length] ++ l.filename ++ BigEndian.encodeList 4 l.date ++ l.data

def Literal.Valid (l : Literal) : Prop :=
  literalFormats.contains l.format = true ∧ l.filename.length < 256 ∧ l.date < 2 ^ 32

def literalBody : Parser Literal := do
  let format ← byte
  if !literalFormats.contains format then
    fail s!"unsupported literal data format 0x{Hex.encode (ByteArray.mk #[format])} (expected b, t or u)"
  let n ← byte
  let filename ← bytes n.toNat
  let date ← bytes 4
  let data ← Parser.rest
  return { format, filename, date := BigEndian.decodeList date, data }

/-- Parse a literal data packet body (all of it). -/
def parseLiteral (body : List UInt8) : Except ParseError Literal :=
  match Parser.run literalBody body with
  | .ok l => if l.serialize = body then .ok l else .error ⟨0, "literal data encoding is not canonical"⟩
  | .error e => .error e

theorem literalBody_serialize (l : Literal) (hv : l.Valid) (pos : Nat) :
    ∃ pos', literalBody ⟨l.serialize, pos⟩ = .ok (l, ⟨[], pos'⟩) := by
  obtain ⟨hf, hn, hd⟩ := hv
  have hn' : (UInt8.ofNat l.filename.length).toNat = l.filename.length := Bytes.toNat_ofNat_of_lt hn
  have h4 := BigEndian.length_encodeList 4 l.date
  have hdec := BigEndian.decodeList_encodeList 4 l.date (by simpa using hd)
  refine ⟨pos + 1 + 1 + l.filename.length + 4 + l.data.length, ?_⟩
  simp only [literalBody, Literal.serialize, List.cons_append, List.nil_append, List.append_assoc,
    bind_apply, byte_cons, hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hn', bytes_append,
    bytes_append' 4 _ _ _ h4, Parser.rest, hdec, pure_apply]

/-- Every valid literal packet body parses back. -/
theorem parseLiteral_serialize (l : Literal) (hv : l.Valid) : parseLiteral l.serialize = .ok l := by
  obtain ⟨p, h⟩ := literalBody_serialize l hv 0
  simp [parseLiteral, Parser.run, h]

/-- A parsed literal packet body re-encodes to exactly its input. -/
theorem serialize_of_parseLiteral {body : List UInt8} {l : Literal} (h : parseLiteral body = .ok l) :
    l.serialize = body := by
  unfold parseLiteral at h
  split at h
  · split at h
    · rename_i he; cases h; exact he
    · cases h
  · cases h

end LeanChat.OpenPGP
