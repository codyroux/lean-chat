import LeanChat.OpenPGP.Packet
import LeanChat.OpenPGP.Key
import LeanChat.OpenPGP.Armor
import LeanChat.Util.Hex
import LeanChat.Util.Time

/-!
# Human-readable packet listings

Used by `lean-chat dev pgp-dump`. `gpgLines` reproduces what `gpg --list-packets` prints for a packet:
the header line for every packet, and the detail lines too for the packets we decode so far (keys,
subkeys, user IDs). Our parser can therefore be compared with gpg's line by line; `Test/Unit/Packet.lean`
and `Test/Unit/Key.lean` do this for every gpg fixture.
-/

namespace LeanChat.OpenPGP.Dump

/-- Lowercase two-digit hex of a byte. -/
def hexByte (b : UInt8) : String := Hex.encode (ByteArray.mk #[b])

/-- The header line `gpg --list-packets` prints for a packet:
    `# off=N ctb=XX tag=T hlen=H plen=P[ partial][ new-ctb]`. gpg prints `plen=0` for partial bodies. -/
def gpgHeaderLine (i : PacketInfo) : String :=
  let partialBody := i.lengthDesc == "partial"
  let plen := if partialBody then 0 else i.packet.body.length
  s!"# off={i.offset} ctb={hexByte i.ctb} tag={i.packet.tag} hlen={i.headerLen} plen={plen}" ++
    (if partialBody then " partial" else "") ++ (if i.newFormat then " new-ctb" else "")

/-- A user ID for display: its UTF-8 text. gpg's listing matches ours for printable ASCII; gpg escapes
    other characters, which we do not reproduce. -/
def userIdText (body : List UInt8) : String :=
  (String.fromUTF8? (Bytes.ofList body)).getD "<user ID is not valid UTF-8>"

/-- The detail lines `gpg --list-packets` prints for one of our keys. -/
def gpgKeyLines (subkey : Bool) (k : PublicKey) : List String :=
  let m := k.material
  [if subkey then ":public sub key packet:" else ":public key packet:",
    s!"	version 4, algo {m.algo.toNat}, created {k.created}, expires 0",
    s!"	pkey[0]: [{(m.oid.length + 1) * 8} bits] {m.gpgName} ({oidDotted m.oid})",
    s!"	pkey[1]: [{bitLength (0x40 :: m.point)} bits]"] ++
  (match m with
    | .cv25519 .. => ["	pkey[2]: [32 bits]"]
    | .ed25519 _ => []) ++
  [s!"	keyid: {upperHex k.keyId}"]

/-- The detail lines gpg prints after the header, for the packets we decode; `[]` for the others. -/
def gpgDetails (p : Packet) : List String :=
  match p.tag with
  | 6 | 14 =>
    match parsePublicKey p.body with
    | .ok k => gpgKeyLines (p.tag == 14) k
    | .error _ => []
  | 13 => [s!":user ID packet: \"{userIdText p.body}\""]
  | _ => []

/-- Header line and details, as `gpg --list-packets` prints them. -/
def gpgLines (i : PacketInfo) : List String := gpgHeaderLine i :: gpgDetails i.packet

/-- Pad a string on the right to `n` characters. -/
def padRight (s : String) (n : Nat) : String := s.pushn ' ' (n - s.length)

/-- One readable line per packet. -/
def describe (i : PacketInfo) : String :=
  let fmt := if i.newFormat then "openpgp" else "legacy"
  let chunks := if i.chunks > 1 then s!", {i.chunks} chunks" else ""
  s!"off={padRight (toString i.offset) 6} ctb={hexByte i.ctb}  tag={padRight (toString i.packet.tag) 3}" ++
    s!"{padRight (tagName i.packet.tag) 54} body={padRight (toString i.packet.body.length) 7}" ++
    s!"header={i.headerLen} ({fmt}, {i.lengthDesc}{chunks})"

/-- One line describing a key: algorithm, curve, creation date, fingerprint, key ID. -/
def keySummary (k : PublicKey) : String :=
  let alg := match k.material with
    | .ed25519 _ => "EdDSALegacy Ed25519Legacy"
    | .cv25519 _ h c => s!"ECDH Curve25519Legacy (KDF {hashAlgoName h}, {cipherAlgoName c})"
  s!"{alg}, created {Time.utcDate k.created}, key ID {upperHex k.keyId}"

/-- Indented detail lines for the default listing, for the packets we decode. -/
def details (p : Packet) : List String :=
  match p.tag with
  | 6 | 14 =>
    match parsePublicKey p.body with
    | .ok k => [s!"    {keySummary k}", s!"    fingerprint {formatFingerprint k.fingerprint}"]
    | .error e =>
      [s!"    not a lean-chat key: {e.msg}",
        s!"    fingerprint {formatFingerprint (fingerprintOfBody p.body)}"]
  | 13 => [s!"    \"{userIdText p.body}\""]
  | _ => []

/-- A transferable public key in the layout of `gpg --fingerprint --with-subkey-fingerprints`, without
    the usage flags (`[SC]`, `[E]`), which come from signatures (Stage 8). -/
def keyBlockLines (b : KeyBlock) : List String :=
  let keyLines (label : String) (k : PublicKey) :=
    [s!"{label}   {k.material.gpgName} {Time.utcDate k.created}",
      s!"      {formatFingerprint k.fingerprint}"]
  keyLines "pub" b.primary ++
    b.userIds.map (fun (u, _) => s!"uid                      {userIdText u}") ++
    b.subkeys.flatMap (fun (k, _) => keyLines "sub" k)

/-- Bytes of a packet stream given as binary or as ASCII armor (detected by its BEGIN line). -/
def binaryOrArmored (input : ByteArray) : Except String ByteArray :=
  let isArmor := match String.fromUTF8? input with
    | some s => (s.splitOn "-----BEGIN PGP ").length != 1
    | none => false
  if isArmor then
    match String.fromUTF8? input with
    | some s => match Armor.decode s with
      | .ok b => .ok b.data
      | .error e => .error (toString e)
    | none => .error "input is not valid UTF-8"
  else .ok input

end LeanChat.OpenPGP.Dump
