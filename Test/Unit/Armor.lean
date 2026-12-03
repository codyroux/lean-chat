import LeanChat.OpenPGP.Armor
import Test.Framework
import Test.Util

/-!
Tests for OpenPGP ASCII armor, mostly against GnuPG output (`Test/Fixtures/gpg/`, made by
`scripts/gen-gpg-fixtures.sh`): our decoder must match gpg's own binary output, and our encoder must
reproduce gpg's armor byte for byte.
-/

namespace LeanChat.Test.Unit.Armor
open LeanChat LeanChat.Test LeanChat.OpenPGP

/-- gpg fixtures: (file stem, expected armor type). -/
def gpgFixtures : List (String × Armor.Kind) :=
  [("alice-pub", .publicKey), ("hello-signed", .message), ("hello-sig", .signature)]

/-- Replace line `i` (0-based) of `text`. -/
def mapLine (text : String) (i : Nat) (f : String → String) : String :=
  let lines := text.splitOn "\n"
  "\n".intercalate (lines.set i (f (lines.getD i "")))

/-- Replace the character at position `j` of a string. -/
def setChar (s : String) (j : Nat) (c : Char) : String := String.ofList (s.toList.set j c)

def isError (r : Except Armor.Error Armor.Block) (p : Armor.Error → Bool) : Bool :=
  match r with
  | .error e => p e
  | .ok _ => false

def decodedData (r : Except Armor.Error Armor.Block) : Option (List UInt8) :=
  match r with
  | .ok b => some (bytesList b.data)
  | .error _ => none

def gpgSuite : Suite := .mk "armor-gpg" do
  for (stem, kind) in gpgFixtures do
    let asc ← IO.FS.readFile (fixture s!"gpg/{stem}.asc")
    let bin ← IO.FS.readBinFile (fixture s!"gpg/{stem}.gpg")
    match Armor.decode asc with
    | .error e => check s!"{stem}: decodes" false (toString e)
    | .ok block =>
      checkEq s!"{stem}: type" block.kind kind
      checkEq s!"{stem}: data equals gpg's binary" (bytesList block.data) (bytesList bin)
      checkEq s!"{stem}: our encoding equals gpg's armor" (Armor.encode { kind, data := bin }) asc

def robustnessSuite : Suite := .mk "armor-robustness" do
  let asc ← IO.FS.readFile (fixture "gpg/alice-pub.asc")
  let bin ← IO.FS.readBinFile (fixture "gpg/alice-pub.gpg")
  let expect := some (bytesList bin)
  checkEq "CRLF line endings" (decodedData (Armor.decode ("\r\n".intercalate (asc.splitOn "\n")))) expect
  checkEq "trailing spaces" (decodedData (Armor.decode (" \n".intercalate (asc.splitOn "\n")))) expect
  checkEq "surrounding text" (decodedData (Armor.decode s!"Hi Bob,\nmy key:\n\n{asc}\nCheers\n")) expect
  -- RFC 9580 makes the checksum line optional.
  let lines := asc.splitOn "\n"
  let noCrc := "\n".intercalate (lines.filter (!·.startsWith "="))
  checkEq "missing checksum line" (decodedData (Armor.decode noCrc)) expect
  -- Headers are kept.
  let withHdr := mapLine asc 0 (· ++ "\nComment: test key\nVersion: X")
  match Armor.decode withHdr with
  | .ok b => checkEq "headers parsed" b.headers [("Comment", "test key"), ("Version", "X")]
  | .error e => check "headers parsed" false (toString e)
  -- Roundtrip on pseudo-random data, every type, with headers.
  let mut ok := true
  for kind in Armor.Kind.all do
    for len in [0, 1, 2, 3, 47, 48, 49, 200, 1000] do
      let data := pseudoRandomBytes len len
      let r := Armor.decode (Armor.encode { kind, data, headers := [("Comment", "x")] })
      ok := ok && match r with
        | .ok b => b.kind == kind && bytesList b.data == bytesList data && b.headers == [("Comment", "x")]
        | .error _ => false
  check "encode/decode roundtrip (all types, 9 lengths)" ok

def rejectionSuite : Suite := .mk "armor-rejection" do
  let asc ← IO.FS.readFile (fixture "gpg/alice-pub.asc")
  -- Line 2 (0-based) is the first base64 line. Changing one character must be detected.
  let flipped := mapLine asc 2 fun l => setChar l 5 (if l.toList[5]! == 'A' then 'B' else 'A')
  check "changed body character → checksum mismatch"
    (isError (Armor.decode flipped) (· matches .checksumMismatch ..))
  let badCrc := "\n".intercalate ((asc.splitOn "\n").map fun l => if l.startsWith "=" then "=AAAA" else l)
  check "wrong checksum → checksum mismatch"
    (isError (Armor.decode badCrc) (· matches .checksumMismatch ..))
  let shortCrc := "\n".intercalate ((asc.splitOn "\n").map fun l => if l.startsWith "=" then "=AA" else l)
  check "malformed checksum line" (isError (Armor.decode shortCrc) (· matches .badChecksumLine ..))
  let endSwapped := "\n".intercalate ((asc.splitOn "\n").map fun l =>
    if l.startsWith "-----END" then "-----END PGP MESSAGE-----" else l)
  check "END line of another type" (isError (Armor.decode endSwapped) (· matches .endMismatch ..))
  let noEnd := "\n".intercalate ((asc.splitOn "\n").filter (!·.startsWith "-----END"))
  check "missing END line" (isError (Armor.decode noEnd) (· matches .unexpectedEnd))
  check "no BEGIN line" (isError (Armor.decode "just some text\n") (· matches .noBeginLine))
  check "unknown type"
    (isError (Armor.decode "-----BEGIN PGP SECRET STUFF-----\n\n-----END PGP SECRET STUFF-----\n")
      (· matches .unknownKind ..))
  -- Without the blank line, the first base64 line is read as a (malformed) header.
  let noBlank := "\n".intercalate ((asc.splitOn "\n").eraseIdx 1)
  check "missing blank line after BEGIN" (isError (Armor.decode noBlank) (· matches .badHeader ..))
  let badChar := mapLine asc 2 fun l => setChar l 3 '*'
  check "non-base64 character" (isError (Armor.decode badChar) (· matches .badBase64))

end LeanChat.Test.Unit.Armor
