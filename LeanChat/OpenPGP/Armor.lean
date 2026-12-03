import LeanChat.Util.Base64
import LeanChat.Util.BigEndian
import LeanChat.Util.Crc24

/-!
# OpenPGP ASCII armor (RFC 4880 §6.2, RFC 9580 §6.2)

```
-----BEGIN PGP PUBLIC KEY BLOCK-----
Comment: optional "Key: Value" header lines
                                              ← blank line
mDMEZ...base64, at most 76 characters per line (we write 64)...
=AbCd                                         ← optional CRC-24 of the data, base64
-----END PGP PUBLIC KEY BLOCK-----
```

**Decoding** accepts:
* text before the BEGIN line (as when armor is pasted into an email) and after the END line;
* LF or CRLF line endings, and trailing spaces or tabs on any line;
* a missing checksum line (RFC 9580 makes it optional).

It rejects:
* unknown block types;
* malformed header lines, or a missing blank line after the headers;
* invalid base64;
* a checksum that doesn't match, if one is present;
* an END line whose type differs from the BEGIN line.

Multi-part armor (`PGP MESSAGE, PART x/y`) is not supported.

**Encoding** writes no headers unless asked, 64-character lines, LF line endings and a CRC-24 line.
GnuPG 2.2 output looks the same.

Line handling works on `List Char` rather than `String`, which keeps the code independent of the
still-changing `String`/`String.Slice` API.
-/

namespace LeanChat.OpenPGP.Armor

/-- The block types we read and write. -/
inductive Kind where
  | message
  | publicKey
  | privateKey
  | signature
  deriving BEq, DecidableEq, Repr, Inhabited

def Kind.label : Kind → String
  | .message => "PGP MESSAGE"
  | .publicKey => "PGP PUBLIC KEY BLOCK"
  | .privateKey => "PGP PRIVATE KEY BLOCK"
  | .signature => "PGP SIGNATURE"

def Kind.all : List Kind := [.message, .publicKey, .privateKey, .signature]

def Kind.ofLabel? (label : String) : Option Kind :=
  Kind.all.find? (·.label == label)

/-- A decoded armor block. -/
structure Block where
  kind : Kind
  headers : List (String × String) := []
  data : ByteArray

/-- Why an armor block was rejected. -/
inductive Error where
  | noBeginLine
  | unknownKind (label : String)
  | badHeader (line : String)
  | unexpectedEnd
  | badBase64
  | badChecksumLine (line : String)
  | checksumMismatch (expected actual : UInt32)
  | endMismatch (line : String)
  deriving BEq, Repr

def Error.toString : Error → String
  | .noBeginLine => "no '-----BEGIN PGP ...-----' line found"
  | .unknownKind l => s!"unsupported armor type '{l}'"
  | .badHeader l => s!"malformed armor header line '{l}' (expected 'Key: Value' or a blank line)"
  | .unexpectedEnd => "armor block ends before its END line"
  | .badBase64 => "armor body is not valid base64"
  | .badChecksumLine l => s!"malformed armor checksum line '{l}'"
  | .checksumMismatch e a => s!"armor checksum mismatch (expected {e}, computed {a})"
  | .endMismatch l => s!"armor END line '{l}' does not match the BEGIN line"

instance : ToString Error := ⟨Error.toString⟩

/-! ## Character-list helpers -/

private def isBlankChar (c : Char) : Bool := c == ' ' || c == '\t' || c == '\r'

/-- Split text into lines on `\n`, removing a trailing `\r` and trailing spaces/tabs from each line. -/
def splitLines (cs : List Char) : List (List Char) :=
  -- `cur` holds the current line reversed, so trailing characters are at its front.
  let rec go : List Char → List Char → List (List Char)
    | [], cur => [cur.dropWhile isBlankChar]
    | '\n' :: rest, cur => cur.dropWhile isBlankChar :: go rest []
    | c :: rest, cur => go rest (c :: cur)
  (go cs []).map List.reverse

/-- Split a list into chunks of `n` elements (the last chunk may be shorter). -/
def chunks {α : Type} (n : Nat) (l : List α) : List (List α) :=
  if n = 0 then [l] else go l l.length
where
  /-- `fuel` bounds the number of chunks; `l.length` is always enough when `n ≥ 1`. -/
  go : List α → Nat → List (List α)
    | [], _ => []
    | l, 0 => [l]
    | l, fuel + 1 => l.take n :: go (l.drop n) fuel

/-- `some suffix` if `pre` is a prefix of `l`. -/
private def stripPrefix? (pre l : List Char) : Option (List Char) :=
  if pre.isPrefixOf l then some (l.drop pre.length) else none

/-- `some middle` if `l = pre ++ middle ++ suf`. -/
private def between? (pre suf l : List Char) : Option (List Char) := do
  let rest ← stripPrefix? pre l
  if suf.isSuffixOf rest then some (rest.take (rest.length - suf.length)) else none

private def dashes : List Char := "-----".toList
private def beginPrefix : List Char := "-----BEGIN ".toList
private def endPrefix : List Char := "-----END ".toList

/-! ## Encoding -/

/-- Characters per base64 line. RFC 9580 allows up to 76; GnuPG writes 64. -/
def lineWidth : Nat := 64

/-- The armor checksum line for `data`: `=` followed by the base64 of its 3-byte CRC-24. -/
def checksumLine (data : ByteArray) : String :=
  "=" ++ Base64.encode (BigEndian.encode 3 (Crc24.compute data).toNat)

/-- Armor a block. -/
def encode (b : Block) : String :=
  let label := b.kind.label
  let body := (chunks lineWidth (Base64.encodeList (Bytes.toList b.data))).map String.ofList
  let headers := b.headers.map fun (k, v) => s!"{k}: {v}"
  let lines := [s!"-----BEGIN {label}-----"] ++ headers ++ [""] ++ body ++
    [checksumLine b.data, s!"-----END {label}-----"]
  String.intercalate "\n" lines ++ "\n"

/-! ## Decoding -/

/-- Parse header lines up to and including the blank separator line. -/
private def parseHeaders : List (List Char) → Except Error (List (String × String) × List (List Char))
  | [] => .error .unexpectedEnd
  | [] :: rest => .ok ([], rest)
  | line :: rest => do
    -- A header is "Key: Value"; split at the first ": ".
    let rec splitAt : List Char → List Char → Option (List Char × List Char)
      | acc, ':' :: ' ' :: v => some (acc.reverse, v)
      | acc, c :: cs => splitAt (c :: acc) cs
      | _, [] => none
    match splitAt [] line with
    | some (k, v) =>
      if k.isEmpty then throw (.badHeader (String.ofList line)) else
      let (hs, rest') ← parseHeaders rest
      return ((String.ofList k, String.ofList v) :: hs, rest')
    | none => throw (.badHeader (String.ofList line))

/-- Collect base64 body lines up to the checksum line or the END line. -/
private def splitBody : List (List Char) → List (List Char) × List (List Char)
  | [] => ([], [])
  | line :: rest =>
    if line.head? == some '=' || endPrefix.isPrefixOf line then ([], line :: rest)
    else
      let (body, rest') := splitBody rest
      (line :: body, rest')

/-- Decode the first armor block in `text`. -/
def decode (text : String) : Except Error Block := do
  let lines := splitLines text.toList
  -- 1. BEGIN line (anything before it is ignored).
  let lines := lines.dropWhile (!beginPrefix.isPrefixOf ·)
  let (beginLine, lines) ← match lines with
    | l :: ls => pure (l, ls)
    | [] => throw .noBeginLine
  let label ← match between? beginPrefix dashes beginLine with
    | some l => pure (String.ofList l)
    | none => throw .noBeginLine
  let kind ← match Kind.ofLabel? label with
    | some k => pure k
    | none => throw (.unknownKind label)
  -- 2. Headers and the blank line.
  let (headers, lines) ← parseHeaders lines
  -- 3. Body.
  let (body, lines) := splitBody lines
  let data ← match Base64.decodeList body.flatten with
    | some bs => pure (Bytes.ofList bs)
    | none => throw .badBase64
  -- 4. Optional checksum.
  let lines ← match lines with
    | line :: rest =>
      if line.head? == some '=' then
        match Base64.decodeList line.tail with
        | some crcBytes =>
          if crcBytes.length != 3 then throw (.badChecksumLine (String.ofList line))
          let expected := (BigEndian.decodeList crcBytes).toUInt32
          let actual := Crc24.compute data
          if expected != actual then throw (.checksumMismatch expected actual)
          pure rest
        | none => throw (.badChecksumLine (String.ofList line))
      else pure (line :: rest)
    | [] => pure []
  -- 5. END line, which must name the same type.
  match lines with
  | endLine :: _ =>
    if !endPrefix.isPrefixOf endLine then throw .unexpectedEnd
    if endLine == s!"-----END {label}-----".toList then
      return { kind, headers, data }
    else throw (.endMismatch (String.ofList endLine))
  | [] => throw .unexpectedEnd

end LeanChat.OpenPGP.Armor
