import LeanChat.OpenPGP.Key
import LeanChat.OpenPGP.Dump
import LeanChat.OpenPGP.Armor
import LeanChat.Util.Time
import Test.Framework
import Test.Util

/-!
Tests for v4 public keys, fingerprints and transferable keys (Stage 7).

* gpg's `--list-packets` detail lines for every key, subkey and user ID packet in the fixtures equal ours.
* Fingerprints, key IDs, algorithms and creation times equal gpg's `--with-colons` listing of Alice's key
  (`alice-pub.colons`), and the RFC 9580 §A.1 sample key has the fingerprint the RFC gives.
* Rejections: other versions, algorithms, curves, point shapes and KDF choices, trailing bytes, and
  packet orders that are not a transferable public key.
* Encode/parse roundtrips on generated keys.
-/

namespace LeanChat.Test.Unit.Key
open LeanChat LeanChat.Test LeanChat.OpenPGP

def packetsOf (bin : ByteArray) : List PacketInfo :=
  match parsePackets (bytesList bin) with
  | .ok ps => ps
  | .error _ => []

/-- gpg's listing split into one block of lines per packet, each starting at its `# off=` line. -/
def gpgBlocks (listing : String) : List (List String) :=
  let lines := (listing.splitOn "\n").filter (· ≠ "")
  let rev := lines.foldl (init := ([] : List (List String))) fun acc l =>
    if l.startsWith "# off=" then [l] :: acc
    else match acc with
      | b :: more => (b ++ [l]) :: more
      | [] => acc
  rev.reverse

def gpgSuite : Suite := .mk "keys-vs-gpg" do
  -- Every packet we decode must be listed exactly as gpg lists it.
  for stem in ["alice-pub", "hello-signed", "hello-sig", "hello-enc", "hello-signenc"] do
    let infos := packetsOf (← IO.FS.readBinFile (fixture s!"gpg/{stem}.gpg"))
    let blocks := gpgBlocks (← IO.FS.readFile (fixture s!"gpg/{stem}.packets"))
    checkEq s!"{stem}: packet count" infos.length blocks.length
    for (i, b) in infos.zip blocks do
      if i.packet.tag ∈ [6, 13, 14] then
        checkEq s!"{stem} @{i.offset}: gpg detail lines (tag {i.packet.tag})" (Dump.gpgLines i) b
  -- Fingerprints and key data against `gpg --with-colons --with-subkey-fingerprints --show-keys`.
  let colons := ((← IO.FS.readFile (fixture "gpg/alice-pub.colons")).splitOn "\n").map (·.splitOn ":")
  let field (rec : String) (i : Nat) : List String :=
    (colons.filter (·.head? == some rec)).map (fun f => f.getD i "")
  let gpgFprs := field "fpr" 9
  let gpgKeys := (colons.filter (fun f => f.head? == some "pub" || f.head? == some "sub")).map
    fun f => (f.getD 3 "", f.getD 4 "", f.getD 5 "")
  match keyBlocks ((packetsOf (← IO.FS.readBinFile (fixture "gpg/alice-pub.gpg"))).map (·.packet)) with
  | .ok [b] =>
    let keys := b.primary :: b.subkeys.map (·.1)
    checkEq "fingerprints equal gpg's" (keys.map (upperHex ·.fingerprint)) gpgFprs
    checkEq "algorithm, key ID and creation time equal gpg's"
      (keys.map fun k => (toString k.material.algo.toNat, upperHex k.keyId, toString k.created)) gpgKeys
    let expected ← IO.FS.readFile (fixture "gpg/alice-fpr.txt")
    checkEq "primary fingerprint equals alice-fpr.txt" (upperHex b.primary.fingerprint) expected.trimAscii.toString
    checkEq "user IDs" (b.userIds.map (Dump.userIdText ·.1)) ["Alice Example <alice@example.org>"]
    checkEq "signatures: 1 on the user ID, 1 on the subkey"
      (b.userIds.map (·.2.length) ++ b.subkeys.map (·.2.length)) [1, 1]
    checkEq "subkey KDF: SHA256, AES128" (b.subkeys.map (fun (k, _) => match k.material with
      | .cv25519 _ h c => some (h.toNat, c.toNat)
      | _ => none)) [some (8, 7)]
    -- gpg's `--fingerprint` listing, minus the usage flags we do not derive yet (Stage 8).
    let listing ← IO.FS.readFile (fixture "gpg/alice-pub.fingerprint")
    let dropFlags (l : String) : String := (l.splitOn " [").headD l
    checkEq "listing equals gpg --fingerprint (without usage flags)" (Dump.keyBlockLines b)
      (((listing.splitOn "
").filter (· ≠ "")).map dropFlags)
  | .ok bs => check s!"one key block (got {bs.length})" false
  | .error e => check "alice-pub is a transferable key" false e

/-- RFC 9580 §A.1: sample v4 Ed25519Legacy key. -/
def rfcSuite : Suite := .mk "keys-rfc9580" do
  let armored ← IO.FS.readFile (fixture "rfc9580/v4-ed25519legacy-key.asc")
  match Armor.decode armored with
  | .error e => check "armor decodes" false (toString e)
  | .ok blk =>
    match packetsOf blk.data with
    | [i] =>
      match parsePublicKey i.packet.body with
      | .ok k =>
        checkEq "fingerprint" (upperHex k.fingerprint) "C959BDBAFA32A2F89A153B678CFDE12197965A9A"
        checkEq "spaced fingerprint" (formatFingerprint k.fingerprint)
          "C959 BDBA FA32 A2F8 9A15  3B67 8CFD E121 9796 5A9A"
        checkEq "key ID" (upperHex k.keyId) "8CFDE12197965A9A"
        checkEq "created 2014-08-19" (Time.utcDate k.created) "2014-08-19"
        checkEq "public point (q without its 0x40 prefix)" (Hex.encode (Bytes.ofList k.material.point))
          "3f098994bdd916ed4053197934e4a87c80733a1280d62f8010992e43ee3b2406"
        checkEq "re-encodes to the packet body" k.serialize i.packet.body
      | .error e => check "key parses" false (toString e)
    | _ => check "one packet" false

def sampleBody : List UInt8 :=
  [4, 0x53, 0xf3, 0x5f, 0x0b, 22, 9, 0x2B, 0x06, 0x01, 0x04, 0x01, 0xDA, 0x47, 0x0F, 0x01, 1, 7, 0x40] ++
    List.replicate 32 0x11

def cvBody (kdf : List UInt8) : List UInt8 :=
  [4, 0, 0, 0, 1, 18, 10, 0x2B, 0x06, 0x01, 0x04, 0x01, 0x97, 0x55, 0x01, 0x05, 0x01, 1, 7, 0x40] ++
    List.replicate 32 0x22 ++ kdf

def errorOf (body : List UInt8) : Option String :=
  match parsePublicKey body with
  | .ok _ => none
  | .error e => some e.msg

def contains (s sub : String) : Bool := (s.splitOn sub).length > 1

def rejects (name : String) (body : List UInt8) (msg : String) : TestM Unit :=
  check name ((errorOf body).any (contains · msg)) s!"{errorOf body}"

def rejectSuite : Suite := .mk "keys-reject" do
  check "well-formed EdDSALegacy body parses" (errorOf sampleBody).isNone
  check "well-formed ECDH body parses" (errorOf (cvBody [3, 1, 10, 9])).isNone
  rejects "version 5" (sampleBody.set 0 5) "version 5"
  rejects "RSA (algorithm 1)" (sampleBody.set 5 1) "algorithm 1"
  rejects "Ed25519 (v6 algorithm 27)" (sampleBody.set 5 27) "algorithm 27"
  rejects "EdDSALegacy with the Curve25519 OID"
    ((cvBody [3, 1, 8, 7]).set 5 22 |>.take (20 + 32)) "unsupported curve"
  rejects "point without the 0x40 prefix" (sampleBody.set 18 0x7F) "0x40"
  rejects "31-byte point" ([4, 0, 0, 0, 1, 22, 9, 0x2B, 0x06, 0x01, 0x04, 0x01, 0xDA, 0x47, 0x0F, 0x01,
    0, 255, 0x40] ++ List.replicate 31 0x11) "32 bytes"
  rejects "KDF with SHA-1" (cvBody [3, 1, 2, 9]) "KDF hash SHA1"
  rejects "KDF with a non-AES cipher" (cvBody [3, 1, 8, 2]) "cipher algorithm 2"
  rejects "KDF with the wrong length byte" (cvBody [4, 1, 8, 9]) "KDF parameters"
  rejects "missing KDF parameters" (cvBody []) "end of input"
  rejects "trailing byte" (sampleBody ++ [0]) "trailing"
  rejects "truncated point" (sampleBody.dropLast) "end of input"
  -- Transferable key structure.
  let key : Packet := ⟨6, sampleBody⟩
  let sub : Packet := ⟨14, cvBody [3, 1, 8, 9]⟩
  let uid : Packet := ⟨13, Bytes.toList (ascii "Bob")⟩
  let sig : Packet := ⟨2, [4]⟩
  let blockErr (ps : List Packet) : Option String :=
    match keyBlocks ps with
    | .ok _ => none
    | .error e => some e
  check "primary, uid, sig, subkey, sig is accepted" (blockErr [key, uid, sig, sub, sig]).isNone
  check "two keys in a row are accepted"
    ((keyBlocks [key, uid, sig, key, uid]).toOption.map (·.length) == some 2)
  check "starts with a signature" ((blockErr [sig, key, uid]).any (contains · "starts with a signature"))
  check "no user ID" ((blockErr [key, sig]).any (contains · "no user ID"))
  check "subkey before user ID" ((blockErr [key, sub, uid]).any (contains · "subkey before any user ID"))
  check "user ID after subkey" ((blockErr [key, uid, sub, uid]).any (contains · "user ID after a subkey"))
  check "user attribute packet" ((blockErr [key, uid, ⟨17, [1]⟩]).any (contains · "User Attribute"))
  check "secret key packet" ((blockErr [⟨5, sampleBody⟩, uid]).any (contains · "tag 5"))
  check "unsupported subkey" ((blockErr [key, uid, ⟨14, sampleBody.set 5 1⟩]).any (contains · "subkey:"))

def roundtripSuite : Suite := .mk "keys-roundtrip" do
  for seed in [1, 2, 3, 4, 5, 6] do
    let pt := Bytes.toList (pseudoRandomBytes (100 + seed) 32)
    let created := seed * 700000007 % (2 ^ 32)
    for m in [KeyMaterial.ed25519 pt, .cv25519 pt 8 7, .cv25519 pt 10 9] do
      let k : PublicKey := ⟨created, m⟩
      checkEq s!"seed {seed} {m.gpgName}: parse (serialize k) = k" (parsePublicKey k.serialize |>.toOption) (some k)
  -- Our encoding is what gpg writes: the sample key body from the RFC is reproduced.
  let k : PublicKey := ⟨0x53f35f0b, .ed25519 (List.replicate 32 0x11)⟩
  checkEq "encoding matches the hand-built sample" k.serialize sampleBody
  checkEq "dates: epoch" (Time.utcDate 0) "1970-01-01"
  checkEq "dates: leap day 2000" (Time.utcDate 951782400) "2000-02-29"
  checkEq "dates: end of 2399" (Time.utcDate 13569465599) "2399-12-31"

end LeanChat.Test.Unit.Key
