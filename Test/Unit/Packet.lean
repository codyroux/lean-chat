import LeanChat.OpenPGP.Packet
import LeanChat.OpenPGP.Mpi
import LeanChat.OpenPGP.Dump
import Test.Framework
import Test.Util

/-!
Tests for packet framing, MPIs and OIDs (Stage 6).

* For every gpg fixture, our packet headers (in `gpg --list-packets` format) must equal gpg's own listing
  (`Test/Fixtures/gpg/*.packets`), including a 21 KB message gpg streamed in partial chunks.
* Hand-built packets cover every header and length form, and every rejection rule.
* Serialization roundtrips at the length-encoding boundaries.
* MPIs and OIDs, including the actual key material in Alice's gpg key.
-/

namespace LeanChat.Test.Unit.Packet
open LeanChat LeanChat.Test LeanChat.OpenPGP

def gpgFixtureStems : List String :=
  ["alice-pub", "hello-signed", "hello-sig", "hello-sig-text", "hello-sig-tag", "hello-sig-crit",
    "hello-enc", "hello-signenc", "big-enc"]

def parseOk (bs : List UInt8) : Option (List PacketInfo) :=
  match parsePackets bs with
  | .ok ps => some ps
  | .error _ => none

def parseErr (bs : List UInt8) : Option String :=
  match parsePackets bs with
  | .ok _ => none
  | .error e => some e.msg

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

def gpgSuite : Suite := .mk "packets-vs-gpg" do
  for stem in gpgFixtureStems do
    let bin ← IO.FS.readBinFile (fixture s!"gpg/{stem}.gpg")
    let listing ← IO.FS.readFile (fixture s!"gpg/{stem}.packets")
    let expected := (listing.splitOn "\n").filter (·.startsWith "# off=")
    match parsePackets (bytesList bin) with
    | .error e => check s!"{stem}: parses" false (toString e)
    | .ok infos =>
      checkEq s!"{stem}: headers equal gpg --list-packets" (infos.map Dump.gpgHeaderLine) expected
  -- The streamed message: its encrypted packet is reassembled from partial chunks.
  let big ← IO.FS.readBinFile (fixture "gpg/big-enc.gpg")
  match parseOk (bytesList big) with
  | some [_, seipd] =>
    check "big-enc: SEIPD uses partial lengths" (seipd.chunks > 1)
    -- Everything after the SEIPD header bytes is body, except one length byte per later chunk.
    checkEq "big-enc: reassembled body length"
      seipd.packet.body.length (big.size - seipd.offset - seipd.headerLen - (seipd.chunks - 1))
  | _ => check "big-enc: two packets" false

def headerSuite : Suite := .mk "packet-headers" do
  -- Legacy format: 1-, 2-, 4-octet and indeterminate lengths (tag 11: ctb 0xAC + length type).
  checkEq "legacy 1-octet" ((parseOk [0xAC, 3, 1, 2, 3]).map (·.map (·.packet)))
    (some [⟨11, [1, 2, 3]⟩])
  checkEq "legacy 2-octet" ((parseOk [0xAD, 0, 2, 7, 8]).map (·.map (·.packet))) (some [⟨11, [7, 8]⟩])
  checkEq "legacy 4-octet" ((parseOk [0xAE, 0, 0, 0, 1, 9]).map (·.map (·.packet))) (some [⟨11, [9]⟩])
  checkEq "legacy indeterminate takes the rest" ((parseOk [0xAF, 4, 5, 6]).map (·.map (·.packet)))
    (some [⟨11, [4, 5, 6]⟩])
  -- OpenPGP format, partial lengths: 512 + 1 + 5 bytes in three chunks.
  let body := (List.range 518).map (·.toUInt8)
  let stream := [0xCB, 0xE9] ++ body.take 512 ++ [0xE0] ++ (body.drop 512).take 1 ++ [5] ++ body.drop 513
  match parseOk stream with
  | some [i] =>
    checkEq "partial: body reassembled" i.packet.body body
    checkEq "partial: three chunks" i.chunks 3
  | _ => check "partial: parses" false
  -- Rejections.
  check "first partial chunk under 512 bytes"
    ((parseErr ([0xCB, 0xE1, 1, 2, 3])).any (contains · "at least 512"))
  check "partial length on a signature packet"
    ((parseErr ([0xC2, 0xE9] ++ List.replicate 512 0 ++ [0])).any (contains · "not allowed"))
  check "bit 7 clear" ((parseErr [0x2C, 0]).any (contains · "bit 7"))
  check "tag 0, OpenPGP format" ((parseErr [0xC0, 0]).any (contains · "reserved"))
  check "tag 0, legacy format" ((parseErr [0x80, 0]).any (contains · "reserved"))
  check "truncated body" ((parseErr [0xCB, 5, 1, 2]).any (contains · "end of input"))
  check "truncated length field" ((parseErr [0xCB, 0xFF, 0, 0]).any (contains · "end of input"))
  check "error position is reported" (match parsePackets [0xCB, 1, 9, 0xCB, 5, 1] with
    | .error e => e.pos == 5
    | .ok _ => false)

/-- Length boundaries of the OpenPGP format: 1 byte up to 191, 2 bytes up to 8383, then 5 bytes. -/
def serializeSuite : Suite := .mk "packet-serialize" do
  for (len, headerBytes) in [(0, 2), (1, 2), (191, 2), (192, 3), (8383, 3), (8384, 6), (70000, 6)] do
    let p : Packet := ⟨11, Bytes.toList (pseudoRandomBytes len len)⟩
    let s := serialize p
    checkEq s!"body {len}: header is {headerBytes} bytes" (s.length - len) headerBytes
    checkEq s!"body {len}: roundtrip" ((parseOk s).map (·.map (·.packet))) (some [p])
  let ps : List Packet := [⟨6, [1, 2]⟩, ⟨13, Bytes.toList (ascii "Alice")⟩, ⟨2, []⟩, ⟨63, [0]⟩]
  checkEq "sequence roundtrip" ((parseOk (serializeAll ps)).map (·.map (·.packet))) (some ps)

def runP {α : Type} (p : Parser α) (bs : List UInt8) : Option α :=
  match Parser.run p bs with
  | .ok a => some a
  | .error _ => none

def mpiSuite : Suite := .mk "mpi-oid" do
  checkEq "encode 0x01 = 1 bit" (encodeMpi [1]) [0, 1, 1]
  checkEq "encode strips leading zeros" (encodeMpi [0, 0, 0x80, 0]) [0, 16, 0x80, 0]
  checkEq "encode zero" (encodeMpi [0, 0]) [0, 0]
  checkEq "decode" (runP mpi [0, 9, 1, 0xFF]) (some [1, 0xFF])
  checkEq "rejects a leading zero byte" (runP mpi [0, 16, 0, 0xFF]) none
  checkEq "rejects a bit count that overstates the value" (runP mpi [0, 10, 1, 0xFF]) none
  checkEq "rejects a truncated value" (runP mpi [0, 16, 0xFF]) none
  checkEq "Ed25519Legacy name" (curveName? ed25519LegacyOid) (some "Ed25519Legacy")
  checkEq "Ed25519Legacy dotted" (oidDotted ed25519LegacyOid) "1.3.6.1.4.1.11591.15.1"
  checkEq "Curve25519Legacy dotted" (oidDotted curve25519LegacyOid) "1.3.6.1.4.1.3029.1.5.1"
  checkEq "P-256 dotted" (oidDotted [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07]) "1.2.840.10045.3.1.7"
  checkEq "OID roundtrip" (runP oid (encodeOid ed25519LegacyOid)) (some ed25519LegacyOid)
  checkEq "OID length 0 rejected" (runP oid [0]) none
  checkEq "OID length 255 rejected" (runP oid (255 :: List.replicate 255 1)) none
  -- Alice's gpg key: version 4, 4-byte time, algorithm, curve OID, then the public point as an MPI.
  let keyFields : Parser (UInt8 × List UInt8 × List UInt8) := do
    let hdr ← Parser.bytes 6
    let o ← oid
    let point ← mpi
    return (hdr[5]!, o, point)
  let bin ← IO.FS.readBinFile (fixture "gpg/alice-pub.gpg")
  match parseOk (bytesList bin) with
  | some ps =>
    let primary := ps.find? (·.packet.tag == 6)
    let sub := ps.find? (·.packet.tag == 14)
    match primary.bind (fun p => (keyFields ⟨p.packet.body, 0⟩).toOption) with
    | some ((algo, o, point), _) =>
      checkEq "primary key: algorithm 22 (EdDSALegacy)" algo.toNat 22
      checkEq "primary key: curve" (curveName? o) (some "Ed25519Legacy")
      check "primary key: 0x40-prefixed 32-byte point" (point.length == 33 && point.head? == some 0x40)
    | none => check "primary key fields parse" false
    match sub.bind (fun p => (keyFields ⟨p.packet.body, 0⟩).toOption) with
    | some ((algo, o, point), c) =>
      checkEq "subkey: algorithm 18 (ECDH)" algo.toNat 18
      checkEq "subkey: curve" (curveName? o) (some "Curve25519Legacy")
      check "subkey: 0x40-prefixed 32-byte point" (point.length == 33 && point.head? == some 0x40)
      checkEq "subkey: KDF parameters (SHA-256, AES-128)" c.rest [3, 1, 8, 7]
    | none => check "subkey fields parse" false
  | none => check "alice-pub parses" false

end LeanChat.Test.Unit.Packet
