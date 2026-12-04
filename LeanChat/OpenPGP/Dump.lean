import LeanChat.OpenPGP.Packet
import LeanChat.OpenPGP.Key
import LeanChat.OpenPGP.Signature
import LeanChat.OpenPGP.SecretKey
import LeanChat.OpenPGP.SignedMessage
import LeanChat.OpenPGP.EncryptedMessage
import LeanChat.OpenPGP.Armor
import LeanChat.Util.Hex
import LeanChat.Util.Time

/-!
# Human-readable packet listings

Used by `lean-chat dev pgp-dump`. `gpgLines` reproduces what `gpg --list-packets` prints for a packet:
the header line for every packet, and the detail lines too for the packets we decode (keys, subkeys,
user IDs, signatures, one-pass signatures, literal data). Our parser can therefore be compared with
gpg's line by line; `Test/Unit/{Packet,Key,Signature,KeyGen,SignedMessage}.lean` do this for every gpg
fixture.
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

/-- gpg's `strtimevalue`: a duration as `1y2d3h4m`, leaving out leading zero units. -/
def gpgDuration (seconds : Nat) : String :=
  let m := seconds / 60
  let (minutes, h) := (m % 60, m / 60)
  let (hours, d) := (h % 24, h / 24)
  let (days, years) := (d % 365, d / 365)
  if years > 0 then s!"{years}y{days}d{hours}h{minutes}m"
  else if days > 0 then s!"{days}d{hours}h{minutes}m"
  else s!"{hours}h{minutes}m"

/-- What gpg prints inside the parentheses of a subpacket line. -/
def gpgSubpacketText (sp : RawSubpacket) : String :=
  let d := sp.data
  let nums (label : String) := label ++ String.join (d.map fun b => s!" {b.toNat}")
  let hexes (label : String) := label ++ String.join (d.map fun b => s!" {(hexByte b).toUpper}")
  let text (l : List UInt8) := (String.fromUTF8? (Bytes.ofList l)).getD "?"
  match sp.type.toNat with
  | 2 => match Subpacket.time? d with
    | some t => s!"sig created {Time.utcDate t}"
    | none => "sig created ?"
  | 3 => match Subpacket.time? d with
    | some 0 => "sig does not expire"
    | some t => s!"sig expires after {gpgDuration t}"
    | none => "sig expires ?"
  | 9 => match Subpacket.time? d with
    | some 0 => "key does not expire"
    | some t => s!"key expires after {gpgDuration t}"
    | none => "key expires ?"
  | 11 => nums "pref-sym-algos:"
  | 16 => s!"issuer key ID {upperHex (Bytes.ofList d)}"
  | 20 => match Notation.decode? d with
    | some n =>
      "notation: " ++ text n.name ++ "=" ++ (if n.humanReadable then text n.value else "[not human readable]")
    | none => "notation: [error]"
  | 21 => nums "pref-hash-algos:"
  | 22 => nums "pref-zip-algos:"
  | 23 => hexes "keyserver preferences:"
  | 27 => hexes "key flags:"
  | 28 => "signer's user ID"
  | 30 => hexes "features:"
  | 33 => match d with
    | v :: fpr => s!"issuer fpr v{v.toNat} {upperHex (Bytes.ofList fpr)}"
    | [] => "issuer fpr ?"
  | _ => "?"

/-- The detail lines `gpg --list-packets` prints for a signature. -/
def gpgSignatureLines (sig : Signature) : List String :=
  let keyId := (sig.issuerKeyId?.map (upperHex ∘ Bytes.ofList)).getD "0000000000000000"
  let sub (hashed : Bool) (sp : RawSubpacket) :=
    s!"\t{if sp.critical then "critical " else ""}{if hashed then "hashed " else ""}subpkt " ++
      s!"{sp.type.toNat} len {sp.data.length} ({gpgSubpacketText sp})"
  [s!":signature packet: algo {algoEdDsaLegacy.toNat}, keyid {keyId}",
    s!"\tversion 4, created {sig.creationTime?.getD 0}, md5len 0, sigclass 0x{hexByte sig.sigType}",
    s!"\tdigest algo {sig.hashAlgo.toNat}, begin of digest " ++
      " ".intercalate (sig.hashPrefix.map hexByte)] ++
  sig.hashed.map (sub true) ++ sig.unhashed.map (sub false) ++
  [s!"\tdata: [{bitLength sig.r} bits]", s!"\tdata: [{bitLength sig.s} bits]"]

/-- The detail lines `gpg --list-packets` prints for one of our unprotected secret keys: the public
    lines, then the secret MPI's size and the checksum before the key ID. -/
def gpgSecretKeyLines (subkey : Bool) (k : SecretKey) : List String :=
  let pubLines := gpgKeyLines subkey k.pub
  let nPub := pubLines.length - 2   -- pkey lines, between the title and the key ID
  let mpiBytes := encodeMpi k.stored
  [if subkey then ":secret sub key packet:" else ":secret key packet:"] ++
    (pubLines.drop 1).take (pubLines.length - 2) ++
    [s!"	skey[{nPub - 1}]: [{bitLength (stripZeros k.stored)} bits]",
     s!"	checksum: {Hex.encode (Bytes.ofList (secretChecksum mpiBytes))}"] ++
    pubLines.drop (pubLines.length - 1)

/-- The detail lines gpg prints after the header, for the packets we decode; `[]` for the others. -/
def gpgDetails (p : Packet) : List String :=
  match p.tag with
  | 6 | 14 =>
    match parsePublicKey p.body with
    | .ok k => gpgKeyLines (p.tag == 14) k
    | .error _ => []
  | 13 => [s!":user ID packet: \"{userIdText p.body}\""]
  | 5 | 7 =>
    match parseSecretKey p.body with
    | .ok k => gpgSecretKeyLines (p.tag == 7) k
    | .error _ => []
  | 2 =>
    match parseSignature p.body with
    | .ok sig => gpgSignatureLines sig
    | .error _ => []
  | 4 =>
    match parseOnePass p.body with
    | .ok o =>
      [s!":onepass_sig packet: keyid {upperHex (Bytes.ofList o.keyId)}",
        s!"	version 3, sigclass 0x{hexByte o.sigType}, digest {o.hashAlgo.toNat}, " ++
          s!"pubkey {algoEdDsaLegacy.toNat}, last={if o.last then 1 else 0}"]
    | .error _ => []
  | 1 =>
    match parsePkesk p.body with
    | .ok k =>
      [s!":pubkey enc packet: version 3, algo {algoEcdh.toNat}, keyid {upperHex (Bytes.ofList k.keyId)}",
        s!"	data: [{bitLength (0x40 :: k.ephemeral)} bits]",
        s!"	data: [{(k.wrapped.length + 1) * 8} bits]"]
    | .error _ => []
  | 18 =>
    match p.body with
    | 1 :: _ => [":encrypted data packet:", s!"	length: {p.body.length}", "	mdc_method: 2"]
    | _ => []
  | 11 =>
    match parseLiteral p.body with
    | .ok l =>
      [":literal data packet:",
        s!"	mode {Char.ofNat l.format.toNat} ({(hexByte l.format).toUpper}), created {l.date}, " ++
          s!"name=\"{userIdText l.filename}\",",
        s!"	raw data: {l.data.length} bytes"]
    | .error _ => []
  | _ => []

/-- Header line and details, as `gpg --list-packets` prints them. For literal data sent in partial
    chunks gpg does not know the length while listing, and says so. -/
def gpgLines (i : PacketInfo) : List String :=
  let details := gpgDetails i.packet
  gpgHeaderLine i ::
    if i.packet.tag == 11 && i.lengthDesc == "partial" && !details.isEmpty then
      details.dropLast ++ ["	raw data: unknown length"]
    else if i.packet.tag == 18 && i.lengthDesc == "partial" && !details.isEmpty then
      details.set 1 "	length: unknown"
    else details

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
  | 5 | 7 =>
    match parseSecretKey p.body with
    | .ok k => [s!"    {keySummary k.pub}, secret part unprotected and consistent",
        s!"    fingerprint {formatFingerprint k.pub.fingerprint}"]
    | .error e => [s!"    not a lean-chat secret key: {e.msg}"]
  | 2 =>
    match parseSignature p.body with
    | .ok sig =>
      let issuer := (sig.issuerKeyId?.map fun i => s!", issuer {upperHex (Bytes.ofList i)}").getD ""
      let created := (sig.creationTime?.map fun t => s!", created {Time.utcDate t}").getD ""
      [s!"    {sigTypeName sig.sigType} signature, {hashAlgoName sig.hashAlgo}{created}{issuer}"] ++
        (notations sig.hashed).map (fun n => s!"    hashed notation {userIdText n.name}={userIdText n.value}") ++
        (notations sig.unhashed).map (fun n => s!"    unhashed notation {userIdText n.name}={userIdText n.value}") ++
        (if sig.hasChatTag then ["    carries the lean-chat tag"] else [])
    | .error e => [s!"    not a lean-chat signature: {e.msg}"]
  | 4 =>
    match parseOnePass p.body with
    | .ok o =>
      [s!"    announces a {sigTypeName o.sigType} signature, {hashAlgoName o.hashAlgo}, key ID " ++
        s!"{upperHex (Bytes.ofList o.keyId)}{if o.last then "" else " (another one-pass signature follows)"}"]
    | .error e => [s!"    not a lean-chat one-pass signature: {e.msg}"]
  | 11 =>
    match parseLiteral p.body with
    | .ok l =>
      [s!"    format {Char.ofNat l.format.toNat}, file name \"{userIdText l.filename}\", date " ++
        s!"{Time.utcDate l.date}, {l.data.length} bytes of data"]
    | .error e => [s!"    not a lean-chat literal packet: {e.msg}"]
  | 1 =>
    match parsePkesk p.body with
    | .ok k =>
      let to := if k.keyId == wildcardKeyId then "a hidden recipient" else s!"key ID {upperHex (Bytes.ofList k.keyId)}"
      [s!"    session key for {to}, ECDH Curve25519 (ephemeral key, {k.wrapped.length}-byte wrapped key)"]
    | .error e => [s!"    not a lean-chat session key packet: {e.msg}"]
  | 18 =>
    match p.body with
    | 1 :: _ => ["    version 1 (CFB with MDC)"]
    | v :: _ => [s!"    version {v.toNat}: not supported by lean-chat"]
    | [] => []
  | _ => []

/-- A transferable public key in the layout of `gpg --fingerprint --with-subkey-fingerprints`. Usage
    flags (`[SC]`, `[E]`) come from the newest valid self-signature. -/
def keyBlockLines (b : KeyBlock) (secret : Bool := false) : List String :=
  let flags (f : Option UInt8) := (f.map fun x => s!" [{usageLetters x}]").getD ""
  let keyLines (label : String) (k : PublicKey) (f : Option UInt8) :=
    [s!"{label}   {k.material.gpgName} {Time.utcDate k.created}{flags f}",
      s!"      {formatFingerprint k.fingerprint}"]
  keyLines (if secret then "sec" else "pub") b.primary (flagsFrom (userIdReports b)) ++
    b.userIds.map (fun (u, _) => s!"uid                      {userIdText u}") ++
    b.subkeys.flatMap (fun (k, sigs) =>
      keyLines (if secret then "ssb" else "sub") k (flagsFrom (subkeyReports b k sigs)))

/-- The lean-chat fingerprint (what contacts compare, `docs/PLAN.md` D7), then the gpg-style listing. -/
def keyIdentityLines (b : KeyBlock) (secret : Bool := false) : List String :=
  ["lean-chat fingerprint:", s!"      {formatFingerprint b.primary.chatFingerprint}", ""] ++
    keyBlockLines b secret

/-- One line per self-signature: good or BAD, with the reason. -/
def selfSignatureLines (b : KeyBlock) : List String :=
  (selfSignatureReports b).map fun r =>
    match r.result with
    | .ok () => s!"  good  {sigTypeName r.sigType} of {r.target}"
    | .error e => s!"  BAD   {sigTypeName r.sigType} of {r.target}: {e}"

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
