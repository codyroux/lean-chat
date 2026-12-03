import LeanChat.OpenPGP.Signature
import LeanChat.OpenPGP.Dump
import LeanChat.OpenPGP.Armor
import Test.Framework
import Test.Util
import Test.Unit.Packet

/-!
Tests for signature subpackets and v4 EdDSALegacy signatures (Stage 8).

* gpg's `--list-packets` detail lines for every signature in the fixtures equal ours, including a
  hashed notation and a critical notation.
* gpg's signatures verify: Alice's self-signatures, a detached binary signature, the signature of an
  inline-signed message, and a text-mode signature (over LF and CRLF text).
* Every single-bit change to a signature packet is rejected, except inside the unhashed area, which the
  signature does not cover (and then nothing signed changes). Changed data, the wrong key, a critical
  notation we don't know, and a certification used as a document signature are rejected too.
* RFC 9580 §A.2: the hash input, digest and signature of the sample signature.
* Signatures we make verify, roundtrip through their encoding, and only the hashed area counts.
-/

namespace LeanChat.Test.Unit.Signature
open LeanChat LeanChat.Test LeanChat.OpenPGP

def packetsOf (bin : ByteArray) : List PacketInfo :=
  match parsePackets (bytesList bin) with
  | .ok ps => ps
  | .error _ => []

def readPacketsOf (rel : String) : IO (List Packet) := do
  let raw ← IO.FS.readBinFile (fixture rel)
  match Dump.binaryOrArmored raw with
  | .ok d => pure ((packetsOf d).map (·.packet))
  | .error e => throw (IO.userError e)

/-- The one key block in Alice's exported key. -/
def aliceKey : IO KeyBlock := do
  match keyBlocks (← readPacketsOf "gpg/alice-pub.gpg") with
  | .ok [b] => pure b
  | _ => throw (IO.userError "alice-pub is not one key block")

def firstSig (ps : List Packet) : IO Signature := do
  match ps.find? (·.tag == 2) with
  | some p => match parseSignature p.body with
    | .ok s => pure s
    | .error e => throw (IO.userError (toString e))
  | none => throw (IO.userError "no signature packet")

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

def errorOf (r : Except String Unit) : String :=
  match r with
  | .ok () => "ok"
  | .error e => e

def gpgBlocks (listing : String) : List (List String) :=
  let lines := (listing.splitOn "\n").filter (· ≠ "")
  let rev := lines.foldl (init := ([] : List (List String))) fun acc l =>
    if l.startsWith "# off=" then [l] :: acc
    else match acc with
      | b :: more => (b ++ [l]) :: more
      | [] => acc
  rev.reverse

def gpgSuite : Suite := .mk "sigs-vs-gpg" do
  let mut compared := 0
  for stem in LeanChat.Test.Unit.Packet.gpgFixtureStems do
    let infos := packetsOf (← IO.FS.readBinFile (fixture s!"gpg/{stem}.gpg"))
    let blocks := gpgBlocks (← IO.FS.readFile (fixture s!"gpg/{stem}.packets"))
    for (i, b) in infos.zip blocks do
      if i.packet.tag == 2 then
        checkEq s!"{stem} @{i.offset}: gpg signature lines" (Dump.gpgLines i) b
        compared := compared + 1
  checkEq "signatures compared (2 self-signatures, 5 detached or inline)" compared 7

/-- The data of a literal data packet: format, name length, name, 4-byte date, then the data. -/
def literalData (body : List UInt8) : List UInt8 :=
  match body with
  | _ :: n :: rest => (rest.drop (n.toNat + 4))
  | _ => []

def verifySuite : Suite := .mk "sigs-verify" do
  let b ← aliceKey
  let reports := selfSignatureReports b
  checkEq "self-signatures: positive certification and subkey binding"
    (reports.map (·.sigType.toNat)) [0x13, 0x18]
  check "self-signatures all good" (reports.all (·.result matches .ok ()))
    (toString (reports.map (errorOf ·.result)))
  let hello := bytesList (← IO.FS.readBinFile (fixture "gpg/hello.txt"))
  let crlf := bytesList (ascii "hello, lean-chat\r\n")
  let sig ← firstSig (← readPacketsOf "gpg/hello-sig.asc")
  checkEq "detached binary signature: good" (errorOf (verifyDocument b.primary sig hello)) "ok"
  check "detached binary signature: CRLF text is different data"
    (contains (errorOf (verifyDocument b.primary sig crlf)) "digest")
  -- The inline-signed message: one-pass signature, literal data, signature.
  let inline ← readPacketsOf "gpg/hello-signed.gpg"
  match inline.find? (·.tag == 11) with
  | some lit =>
    checkEq "inline-signed message: literal data is hello.txt" (literalData lit.body) hello
    checkEq "inline-signed message: good"
      (errorOf (verifyDocument b.primary (← firstSig inline) (literalData lit.body))) "ok"
  | none => check "inline-signed message has literal data" false
  let text ← firstSig (← readPacketsOf "gpg/hello-sig-text.asc")
  checkEq "text signature is type 0x01" text.sigType.toNat 1
  checkEq "text signature over LF text: good" (errorOf (verifyDocument b.primary text hello)) "ok"
  checkEq "text signature over CRLF text: good" (errorOf (verifyDocument b.primary text crlf)) "ok"
  checkEq "canonical text" (canonicalText (bytesList (ascii "a\nb\r\nc\n\n")))
    (bytesList (ascii "a\r\nb\r\nc\r\n\r\n"))
  -- Notations.
  let tagged ← firstSig (← readPacketsOf "gpg/hello-sig-tag.asc")
  checkEq "tagged signature: good" (errorOf (verifyDocument b.primary tagged hello)) "ok"
  check "tagged signature carries the chat tag (hashed)" tagged.hasChatTag
  check "plain signature does not carry the chat tag" (!sig.hasChatTag)
  let crit ← firstSig (← readPacketsOf "gpg/hello-sig-crit.asc")
  check "critical unknown notation: rejected"
    (contains (errorOf (verifyDocument b.primary crit hello)) "critical notation")
  -- Wrong data, key and signature type.
  check "changed data: rejected" (errorOf (verifyDocument b.primary sig (hello.set 0 0x48)) != "ok")
  let sub := (b.subkeys.head?.map (·.1)).getD default
  check "encryption subkey cannot verify"
    (contains (errorOf (verifyDocument sub sig hello)) "encryption key")
  let other : PublicKey := ⟨0, .ed25519 (List.replicate 32 9)⟩
  check "other key: issuer mismatch" (contains (errorOf (verifyDocument other sig hello)) "issuer")
  let cert? := (b.userIds.head?.bind (·.2.head?)).bind (fun p => (parseSignature p.body).toOption)
  check "certification used as a document signature: rejected"
    ((cert?.map fun c => contains (errorOf (verifyDocument b.primary c hello)) "not a document signature")
      == some true)

/-- The parts of a signature that its digest and value fix. -/
def signedParts (s : Signature) := (s.sigType, s.hashAlgo, s.hashed, s.hashPrefix, s.r, s.s)

/-- Every single-bit change to the detached signature packet is rejected, except changes inside the
    unhashed area, which the signature does not cover. Those must leave every signed part unchanged. -/
def bitFlipSuite : Suite := .mk "sigs-bitflip" do
  let b ← aliceKey
  let hello := bytesList (← IO.FS.readBinFile (fixture "gpg/hello.txt"))
  let some p := (← readPacketsOf "gpg/hello-sig.gpg").find? (·.tag == 2)
    | check "signature packet" false
  let .ok orig := parseSignature p.body | check "signature parses" false
  -- Byte offsets of the unhashed area's contents.
  let start := 6 + (encodeSubpackets orig.hashed).length + 2
  let stop := start + (encodeSubpackets orig.unhashed).length
  let mut accepted : List (Nat × Nat) := []
  let mut changedSigned : List (Nat × Nat) := []
  let mut tried := 0
  for i in List.range p.body.length do
    for bit in List.range 8 do
      let body := p.body.modify i (· ^^^ (1 <<< bit.toUInt8))
      tried := tried + 1
      match parseSignature body with
      | .error _ => pure ()
      | .ok s =>
        if verifyDocument b.primary s hello matches .ok () then
          accepted := (i, bit) :: accepted
          if signedParts s != signedParts orig then changedSigned := (i, bit) :: changedSigned
  checkEq s!"of {tried} single-bit changes, accepted ones are all in the unhashed area"
    (accepted.filter fun (i, _) => i < start || i ≥ stop) []
  checkEq "accepted changes leave every signed part unchanged" changedSigned []
  check "the issuer key ID bytes are checked (no accepted change in them)"
    (accepted.all fun (i, _) => i < stop - 8)
  checkEq "the unchanged packet is accepted"
    ((parseSignature p.body).toOption.map (verifyDocument b.primary · hello |>.isOk)) (some true)

/-- RFC 9580 §A.2: sample v4 Ed25519Legacy signature over "OpenPGP" by the §A.1 key. -/
def rfcSuite : Suite := .mk "sigs-rfc9580" do
  let keyPackets ← readPacketsOf "rfc9580/v4-ed25519legacy-key.asc"
  let some kp := keyPackets.head? | check "key packet" false
  let .ok key := parsePublicKey kp.body | check "key parses" false
  let sig ← firstSig (← readPacketsOf "rfc9580/v4-ed25519legacy-sig.asc")
  let msg := bytesList (ascii "OpenPGP")
  checkEq "hash input (m)"
    (Hex.encode (Bytes.ofList (documentHashInput sig.sigType msg ++ trailer sig.sigType sig.hashAlgo sig.hashed)))
    "4f70656e504750040016080006050255f95f9504ff0000000c"
  checkEq "digest (d)" ((sig.digest? (documentHashInput sig.sigType msg)).map Hex.encode)
    (some "f6220a3f757814f4c2176ffbb68b00249cd4ccdc059c4b34ad871f30b1740280")
  checkEq "r" (Hex.encode (Bytes.ofList (padLeft 32 sig.r)))
    "56f90cca98e2102637bd983fdb16c131dfd27ed82bf4dde5606e0d756aed3366"
  checkEq "s" (Hex.encode (Bytes.ofList (padLeft 32 sig.s)))
    "d09c4fa11527f038e0f57f2201d82f2ea2c9033265fa6ceb489e854bae61b404"
  checkEq "created 2015-09-16" (sig.creationTime?.map Time.utcDate) (some "2015-09-16")
  checkEq "verifies" (errorOf (verifyDocument key sig msg)) "ok"
  check "rejects other data" (errorOf (verifyDocument key sig (bytesList (ascii "OpenPGQ"))) != "ok")

/-- A key and signatures of our own. -/
def signSuite : Suite := .mk "sigs-sign" do
  let some seed := (BytesN.ofBytes? (pseudoRandomBytes 77 32) : Option Crypto.Ed25519.Seed)
    | check "seed" false
  let some pk := Crypto.Ed25519.publicKey seed | check "public key" false
  let key : PublicKey := ⟨1800000000, .ed25519 (Bytes.toList pk.val)⟩
  let fpr := Bytes.toList key.fingerprint
  let hashed := [Subpacket.issuerFingerprint fpr, Subpacket.creationTime 1800000001, chatTag.subpacket]
  let unhashed := [Subpacket.issuerKeyId (Bytes.toList key.keyId)]
  let doc := bytesList (ascii "a lean-chat envelope")
  for hashAlgo in [8, 10] do
    match sign seed 0x00 hashAlgo hashed unhashed doc with
    | none => check s!"hash {hashAlgo}: sign" false
    | some sig =>
      checkEq s!"hash {hashAlgo}: verifies" (errorOf (verifyDocument key sig doc)) "ok"
      checkEq s!"hash {hashAlgo}: encoding roundtrip" (parseSignature sig.serialize |>.toOption) (some sig)
      check s!"hash {hashAlgo}: carries the chat tag" sig.hasChatTag
  let some sig := sign seed 0x00 8 hashed unhashed doc | check "sign" false
  -- The hashed area is covered; the unhashed area is not.
  let noTag := { sig with hashed := hashed.take 2 }
  check "removing the hashed tag breaks the signature" (errorOf (verifyDocument key noTag doc) != "ok")
  let movedTag := { noTag with unhashed := chatTag.subpacket :: unhashed }
  check "a tag in the unhashed area does not count" (!movedTag.hasChatTag)
  let extraUnhashed := { sig with unhashed := unhashed ++ [⟨false, 99, [1, 2, 3]⟩] }
  checkEq "unhashed additions still verify (they are not signed)"
    (errorOf (verifyDocument key extraUnhashed doc)) "ok"
  let critUnhashed := { sig with unhashed := unhashed ++ [⟨true, 99, []⟩] }
  check "a critical unknown subpacket is rejected even when unhashed"
    (contains (errorOf (verifyDocument key critUnhashed doc)) "critical subpacket of type 99")
  let noTime := sign seed 0x00 8 (hashed.drop 2) unhashed doc
  check "no creation time: rejected"
    ((noTime.map fun s => contains (errorOf (verifyDocument key s doc)) "creation time") == some true)
  check "unsupported hash (SHA-1): cannot sign" (sign seed 0x00 2 hashed unhashed doc).isNone
  -- Canonical encoding: the 5-byte length form for a 22-byte subpacket is refused.
  let body := sig.serialize
  -- The hashed area starts at byte 6 with subpacket 33 (length 22 = one byte).
  check "hashed area starts with a 1-byte length" (body.getD 6 0 == 22)
  let nonCanonical := body.take 4 ++ BigEndian.encodeList 2 ((encodeSubpackets sig.hashed).length + 4) ++
    [255, 0, 0, 0, 22] ++ body.drop 7
  check "non-canonical subpacket length: rejected"
    ((match parseSignature nonCanonical with
      | .error e => contains e.msg "canonical"
      | .ok _ => false))
  -- Subpacket length boundaries and notations.
  for n in [0, 1, 191, 192, 16319, 16320, 70000] do
    let sp : RawSubpacket := ⟨n % 2 == 0, 100, List.replicate n 7⟩
    checkEq s!"subpacket with {n} data bytes: roundtrip" (parseSubpackets (encodeSubpacket sp) |>.toOption)
      (some [sp])
  checkEq "1-byte / 2-byte / 5-byte lengths"
    ([191, 192, 16319, 16320].map (encodeSubLength · |>.length)) [1, 2, 2, 5]
  checkEq "notation roundtrip" (Notation.decode? chatTag.encode) (some chatTag)
  checkEq "chat tag notation data length (gpg: len 28)" (chatTag.subpacket.data.length) 28

end LeanChat.Test.Unit.Signature
