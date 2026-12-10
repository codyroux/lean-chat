import Std.Http
import LeanChat.Trust.FFI
import LeanChat.Crypto.Random
import LeanChat.Util.Base64
import LeanChat.Util.Hex
import LeanChat.Crypto.Hash

/-!
# TLS: BearSSL's engine, driven from Lean sockets

BearSSL's SSL engine (`Trust.FFI.TlsEngine`) is a state machine over buffers: it never touches the
network. This module moves the bytes:

* **Credentials.** The server's certificate chain and EC private key, read from PEM files: PEM and
  the few DER structures needed (`ECPrivateKey` (SEC1), PKCS#8, and in a certificate its public key and
  signature algorithm) are decoded here, in Lean, so the C side parses nothing of ours. EC keys only
  (P-256, P-384, P-521); RSA keys and encrypted keys are refused. A key whose file names its public
  key must be the certificate's.
* **`Conn`**, one TLS connection: a *pump* task owns the engine and the socket. It sends the records
  the engine produces, gives it the records received, and passes plaintext through two channels:
  `incoming` (from the peer) and `outgoing` (to the peer). `Conn` is a `Std.Http.Transport`, so
  `Std.Http`'s HTTP/1.1 server runs over it unchanged. Closing `outgoing` makes the pump flush what is
  left, send `close_notify`, and stop when the peer closes too, or after `closeWaitMs`.
* **`serve`**: `Std.Http.Server.serve` with each accepted connection wrapped in TLS.
* **`connect`**: a client connection that accepts exactly one server key (`x509_knownkey`); the
  tests use it now, the HTTPS client builds on it in Stage 21.

TLS 1.2 only (BearSSL's newest), no renegotiation. The engine's randomness is 32 bytes from the OS
CSPRNG per connection. TLS is defence in depth (`docs/PLAN.md` §4): the security theorems do not
depend on anything here.
-/

namespace LeanChat.Net.Tls

open Std Std.Async Std.Async.TCP Std.Http
open LeanChat.Trust.FFI

/-! ## PEM and DER -/

/-- The blocks of a PEM text: label (`CERTIFICATE`, `PRIVATE KEY`, …) and contents. Text outside the
    blocks is ignored; a block that is not closed, or not base64, is an error. -/
def pemBlocks (text : String) : Except String (List (String × ByteArray)) := do
  let mut out : Array (String × ByteArray) := #[]
  let mut cur : Option (String × String) := none
  for raw in text.splitOn "\n" do
    let line := raw.trimAscii.toString
    match cur with
    | none =>
      if line.startsWith "-----BEGIN " && line.endsWith "-----" then
        cur := some (((line.drop 11).dropEnd 5).toString, "")
    | some (label, body) =>
      if line == s!"-----END {label}-----" then
        let some der := Base64.decode body | throw s!"PEM block {label}: not base64"
        out := out.push (label, der)
        cur := none
      else if line.startsWith "-----" then
        throw s!"PEM block {label}: no END line"
      else if line.contains ':' then
        throw s!"PEM block {label}: has headers (an encrypted key?)"
      else
        cur := some (label, body ++ line)
  if let some (label, _) := cur then throw s!"PEM block {label}: no END line"
  return out.toList

/-- A DER element: its tag and contents. -/
structure Tlv where
  tag : UInt8
  body : ByteArray

/-- The DER element at `pos` and the position after it. Definite lengths up to 4 bytes. -/
def derRead (b : ByteArray) (pos : Nat) : Except String (Tlv × Nat) := do
  if pos + 2 > b.size then throw "DER: truncated"
  let tag := b.get! pos
  let l0 := (b.get! (pos + 1)).toNat
  let (len, hdr) ← if l0 < 0x80 then pure (l0, 2) else do
    let k := l0 - 0x80
    if k == 0 || k > 4 then throw "DER: unsupported length"
    if pos + 2 + k > b.size then throw "DER: truncated"
    pure ((List.range k).foldl (fun acc i => acc * 256 + (b.get! (pos + 2 + i)).toNat) 0, 2 + k)
  if pos + hdr + len > b.size then throw "DER: truncated"
  return ({ tag, body := b.extract (pos + hdr) (pos + hdr + len) }, pos + hdr + len)

/-- All the DER elements in `b`, one after another. -/
def derItems (b : ByteArray) : Except String (List Tlv) := do
  let mut pos := 0
  let mut out : Array Tlv := #[]
  for _ in [0:b.size] do
    if pos ≥ b.size then break
    let (t, next) ← derRead b pos
    out := out.push t
    pos := next
  return out.toList

/-- The contents of a single DER element with `tag` that is all of `b`. -/
def derOne (b : ByteArray) (tag : UInt8) (what : String) : Except String ByteArray := do
  match ← derItems b with
  | [t] => if t.tag == tag then return t.body else throw s!"{what}: unexpected DER tag {t.tag}"
  | _ => throw s!"{what}: not a single DER element"

def tagSeq : UInt8 := 0x30
def tagInt : UInt8 := 0x02
def tagOctets : UInt8 := 0x04
def tagOid : UInt8 := 0x06
def tagBits : UInt8 := 0x03

def bytes (l : List UInt8) : ByteArray := ⟨l.toArray⟩

def oidEcPublicKey : ByteArray := bytes [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x02, 0x01]
def oidRsaEncryption : ByteArray := bytes [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01, 0x01]
/-- `ecdsa-with-…` signature algorithms start with this (1.2.840.10045.4). -/
def oidEcdsaPrefix : ByteArray := bytes [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x04]
/-- PKCS #1 RSA signature algorithms start with this (1.2.840.113549.1.1). -/
def oidRsaPrefix : ByteArray := bytes [0x2A, 0x86, 0x48, 0x86, 0xF7, 0x0D, 0x01, 0x01]

/-- BearSSL's curve number for a named-curve OID: P-256 23, P-384 24, P-521 25. -/
def curveOfOid (oid : ByteArray) : Except String UInt32 :=
  if oid == bytes [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07] then .ok 23
  else if oid == bytes [0x2B, 0x81, 0x04, 0x00, 0x22] then .ok 24
  else if oid == bytes [0x2B, 0x81, 0x04, 0x00, 0x23] then .ok 25
  else .error "unsupported elliptic curve (P-256, P-384 and P-521 are supported)"

def curveName : UInt32 → String
  | 23 => "P-256"
  | 24 => "P-384"
  | 25 => "P-521"
  | n => s!"curve {n}"

def startsWith (b p : ByteArray) : Bool := b.size ≥ p.size && b.extract 0 p.size == p

/-! ## Keys and certificates -/

/-- An EC private key. -/
structure EcPrivateKey where
  curve : UInt32
  /-- The scalar, big-endian. -/
  scalar : ByteArray
  /-- The public key, if the key file includes it (uncompressed point). -/
  publicPoint : Option ByteArray := none

/-- An EC public key: curve and uncompressed point. -/
structure EcPublicKey where
  curve : UInt32
  point : ByteArray
  deriving BEq

/-- A BIT STRING's bits, which must be whole bytes. -/
def bitString (body : ByteArray) : Except String ByteArray := do
  unless body.size ≥ 1 && body.get! 0 == 0 do throw "a BIT STRING with unused bits"
  return body.extract 1 body.size

/-- SEC1 `ECPrivateKey` (RFC 5915); `outer` is the curve from a PKCS #8 wrapper. -/
def parseSec1 (der : ByteArray) (outer : Option UInt32 := none) : Except String EcPrivateKey := do
  match ← derItems (← derOne der tagSeq "EC private key") with
  | v :: k :: rest =>
    unless v.tag == tagInt && v.body == bytes [1] do throw "EC private key: not version 1"
    unless k.tag == tagOctets && k.body.size > 0 do throw "EC private key: no private key"
    let mut curve := outer
    let mut point := none
    for t in rest do
      if t.tag == 0xA0 then
        let c ← curveOfOid (← derOne t.body tagOid "EC private key parameters")
        if let some o := outer then
          unless o == c do throw "EC private key: two different curves"
        curve := some c
      else if t.tag == 0xA1 then
        point := some (← bitString (← derOne t.body tagBits "EC public key"))
    let some c := curve | throw "EC private key: the curve is not named"
    return { curve := c, scalar := k.body, publicPoint := point }
  | _ => throw "EC private key: too short"

/-- PKCS #8 `PrivateKeyInfo` (RFC 5208) holding an EC key. -/
def parsePkcs8 (der : ByteArray) : Except String EcPrivateKey := do
  match ← derItems (← derOne der tagSeq "private key") with
  | v :: alg :: key :: _ =>
    unless v.tag == tagInt && v.body == bytes [0] do throw "private key: not PKCS #8 version 0"
    unless alg.tag == tagSeq do throw "private key: no algorithm"
    match ← derItems alg.body with
    | [a, p] =>
      unless a.tag == tagOid do throw "private key: no algorithm"
      if a.body == oidRsaEncryption then throw "an RSA key: lean-chat serves EC keys only (make a P-256 key)"
      unless a.body == oidEcPublicKey do throw "private key: not an EC key"
      unless p.tag == tagOid do throw "EC private key: the curve is not named"
      unless key.tag == tagOctets do throw "private key: no key"
      parseSec1 key.body (some (← curveOfOid p.body))
    | a :: _ =>
      if a.tag == tagOid && a.body == oidRsaEncryption then
        throw "an RSA key: lean-chat serves EC keys only (make a P-256 key)"
      throw "private key: not an EC key"
    | [] => throw "private key: no algorithm"
  | _ => throw "private key: too short"

/-- The EC private key in a PEM text (`PRIVATE KEY` or `EC PRIVATE KEY`). -/
def parsePrivateKey (text : String) : Except String EcPrivateKey := do
  for (label, der) in ← pemBlocks text do
    match label with
    | "PRIVATE KEY" => return ← parsePkcs8 der
    | "EC PRIVATE KEY" => return ← parseSec1 der
    | "ENCRYPTED PRIVATE KEY" => throw "the key is encrypted: lean-chat needs it unencrypted (openssl pkcs8 -nocrypt)"
    | "RSA PRIVATE KEY" => throw "an RSA key: lean-chat serves EC keys only (make a P-256 key)"
    | _ => pure ()
  throw "no private key (PEM PRIVATE KEY or EC PRIVATE KEY) found"

/-- The certificates in a PEM text, in order (DER). -/
def parseCertificates (text : String) : Except String (Array ByteArray) := do
  let certs := ((← pemBlocks text).filter (·.1 == "CERTIFICATE")).map (·.2)
  if certs.isEmpty then throw "no certificate (PEM CERTIFICATE) found"
  return certs.toArray

/-- A certificate's parts: `tbsCertificate`'s elements, and the signature algorithm's OID. -/
def certParts (der : ByteArray) : Except String (List Tlv × ByteArray) := do
  match ← derItems (← derOne der tagSeq "certificate") with
  | [tbs, alg, _sig] =>
    unless tbs.tag == tagSeq && alg.tag == tagSeq do throw "certificate: malformed"
    let some oid := (← derItems alg.body).head? | throw "certificate: no signature algorithm"
    unless oid.tag == tagOid do throw "certificate: malformed signature algorithm"
    return (← derItems tbs.body, oid.body)
  | _ => throw "certificate: malformed"

/-- The EC public key of a certificate. -/
def certPublicKey (der : ByteArray) : Except String EcPublicKey := do
  let (tbs, _) ← certParts der
  -- [0] version (optional), serial, signature, issuer, validity, subject, subjectPublicKeyInfo, …
  let fields := if tbs.head?.map (·.tag) == some 0xA0 then tbs.drop 1 else tbs
  let some spki := fields[5]? | throw "certificate: no public key"
  match ← derItems spki.body with
  | [alg, key] =>
    match ← derItems alg.body with
    | [a, p] =>
      if a.body == oidRsaEncryption then throw "the certificate has an RSA key: lean-chat serves EC keys only"
      unless a.tag == tagOid && a.body == oidEcPublicKey && p.tag == tagOid do
        throw "the certificate's key is not an EC key on a named curve"
      unless key.tag == tagBits do throw "certificate: malformed public key"
      return { curve := ← curveOfOid p.body, point := ← bitString key.body }
    | a :: _ =>
      if a.body == oidRsaEncryption then throw "the certificate has an RSA key: lean-chat serves EC keys only"
      throw "the certificate's key is not an EC key"
    | [] => throw "certificate: malformed public key"
  | _ => throw "certificate: malformed public key"

/-- Whether a certificate was signed with an RSA key (`true`) or an EC key (`false`). -/
def certSignedWithRsa (der : ByteArray) : Except String Bool := do
  let (_, oid) ← certParts der
  if startsWith oid oidEcdsaPrefix then return false
  if startsWith oid oidRsaPrefix then return true
  throw "certificate: unsupported signature algorithm"

/-- What a TLS server needs: its certificate chain (DER, its own first), and its private key. -/
structure ServerCredentials where
  chain : Array ByteArray
  issuerRsa : Bool
  key : EcPrivateKey
  /-- The public key in the server's certificate. -/
  publicKey : EcPublicKey

/-- Check and assemble the credentials from the PEM texts of the certificate chain and the key. -/
def ServerCredentials.parse (certText keyText : String) : Except String ServerCredentials := do
  let chain ← (parseCertificates certText).mapError (s!"certificate file: {·}")
  let pub ← (certPublicKey chain[0]!).mapError (s!"certificate file: {·}")
  let issuerRsa ← (certSignedWithRsa chain[0]!).mapError (s!"certificate file: {·}")
  let key ← (parsePrivateKey keyText).mapError (s!"key file: {·}")
  unless key.curve == pub.curve do
    throw s!"the key ({curveName key.curve}) is not on the certificate's curve ({curveName pub.curve})"
  if let some p := key.publicPoint then
    unless p == pub.point do throw "the key does not belong to the certificate (their public keys differ)"
  return { chain, issuerRsa, key, publicKey := pub }

def ServerCredentials.load (certPath keyPath : System.FilePath) : IO ServerCredentials := do
  match ServerCredentials.parse (← IO.FS.readFile certPath) (← IO.FS.readFile keyPath) with
  | .ok c => pure c
  | .error e => throw (IO.userError e)

/-! ## The engine -/

def stClosed : UInt32 := 1
def stSendRec : UInt32 := 2
def stRecvRec : UInt32 := 4
def stSendApp : UInt32 := 8
def stRecvApp : UInt32 := 16

def has (st flag : UInt32) : Bool := st &&& flag != 0

/-- A server engine for `c`, ready for a client's hello. -/
def serverEngine (c : ServerCredentials) : IO TlsEngine := do
  tlsServerNew c.chain (if c.issuerRsa then 1 else 0) c.key.curve c.key.scalar (← Crypto.Random.bytes 32)

/-- A BearSSL error code, in words. -/
def errorText (code : UInt32) : String :=
  let names : List (UInt32 × String) := [
    (0, "none"), (3, "unsupported TLS version"), (4, "bad TLS version"), (7, "bad record MAC (data changed)"),
    (8, "no randomness"), (9, "unknown record type"), (10, "unexpected message"),
    (14, "bad handshake message"), (16, "no common cipher suite"), (24, "bad Finished message"),
    (26, "unsupported algorithm"), (27, "bad signature"), (31, "I/O error"),
    (48, "the certificate's dates cannot be read"), (54, "the certificate has expired or is not yet valid"),
    (56, "the certificate is not for this server name"),
    (62, "the certificate does not lead to a trusted CA certificate")]
  if code ≥ 512 then s!"sent fatal alert {code - 512}"
  else if code ≥ 256 then s!"the peer sent fatal alert {code - 256}"
  else match names.lookup code with
    | some n => s!"{n} (BearSSL error {code})"
    | none => s!"BearSSL error {code}"

/-! ## The server's key, and pins -/

/-- The server's public key, as the client engine received it (`tlsServerKey`). -/
inductive ServerKey where
  | ec (curve : UInt32) (point : ByteArray)
  | rsa (n e : ByteArray)

/-- Decode `tlsServerKey`'s encoding. -/
def ServerKey.decode (b : ByteArray) : Option ServerKey :=
  if b.size ≥ 3 && b.get! 0 == 2 then some (.ec (b.get! 1).toUInt32 (b.extract 2 b.size))
  else if b.size ≥ 3 && b.get! 0 == 1 then
    let nlen := (b.get! 1).toNat * 256 + (b.get! 2).toNat
    if 3 + nlen < b.size then some (.rsa (b.extract 3 (3 + nlen)) (b.extract (3 + nlen) b.size)) else none
  else none

/-- `n` in big-endian bytes, without leading zeros (at least one byte). -/
def beBytes (n : Nat) : List UInt8 :=
  if _h : n < 256 then [n.toUInt8] else beBytes (n / 256) ++ [(n % 256).toUInt8]
termination_by n
decreasing_by omega

/-- A DER element: tag, length (definite, minimal), contents. -/
def derEncode (tag : UInt8) (body : ByteArray) : ByteArray :=
  let len := if body.size < 0x80 then [body.size.toUInt8]
    else let l := beBytes body.size; (0x80 + l.length).toUInt8 :: l
  bytes (tag :: len) ++ body

/-- An unsigned big-endian integer as a DER INTEGER: no leading zeros, and a zero byte first if the
    top bit is set. -/
def derUInt (b : ByteArray) : ByteArray :=
  let l := b.toList.dropWhile (· == 0)
  let l := if l.isEmpty then [0] else l
  derEncode tagInt (bytes (if l.head! ≥ 0x80 then 0 :: l else l))

def oidOfCurve : UInt32 → Option ByteArray
  | 23 => some (bytes [0x2A, 0x86, 0x48, 0xCE, 0x3D, 0x03, 0x01, 0x07])
  | 24 => some (bytes [0x2B, 0x81, 0x04, 0x00, 0x22])
  | 25 => some (bytes [0x2B, 0x81, 0x04, 0x00, 0x23])
  | _ => none

/-- The key's standard DER `SubjectPublicKeyInfo`, as certificates carry it (RFC 5480 for EC keys,
    RFC 8017 for RSA keys). DER is canonical, so this is byte for byte the certificate's. -/
def ServerKey.spki : ServerKey → Except String ByteArray
  | .ec curve point => do
    let some oid := oidOfCurve curve | throw s!"unsupported elliptic curve {curve}"
    return derEncode tagSeq (derEncode tagSeq (derEncode tagOid oidEcPublicKey ++ derEncode tagOid oid) ++
      derEncode tagBits (bytes [0] ++ point))
  | .rsa n e =>
    return derEncode tagSeq (derEncode tagSeq (derEncode tagOid oidRsaEncryption ++ bytes [0x05, 0x00]) ++
      derEncode tagBits (bytes [0] ++ derEncode tagSeq (derUInt n ++ derUInt e)))

/-- A certificate's `SubjectPublicKeyInfo`, as it is in the certificate. -/
def certSpki (der : ByteArray) : Except String ByteArray := do
  let (tbs, _) ← certParts der
  let fields := if tbs.head?.map (·.tag) == some 0xA0 then tbs.drop 1 else tbs
  let some spki := fields[5]? | throw "certificate: no public key"
  unless spki.tag == tagSeq do throw "certificate: malformed public key"
  return derEncode spki.tag spki.body

/-- A pin: the SHA-256 of a key's `SubjectPublicKeyInfo`, as curl's `--pinnedpubkey` (and HPKP)
    use. It is the same for every certificate that carries the key. -/
def pinOfSpki (spki : ByteArray) : ByteArray := Crypto.Hash.sha256 spki

/-- The pin of the key in a certificate (DER). -/
def certPin (der : ByteArray) : Except String ByteArray := pinOfSpki <$> certSpki der

/-- A pin as text: `sha256//` and the hash in base64 (curl's format). -/
def showPin (h : ByteArray) : String := "sha256//" ++ Base64.encode h

/-- Pins as text: `sha256//BASE64` or 64 hex digits; several separated by `;` (a key and its
    replacement, during a change of key). -/
def parsePins (s : String) : Except String (List ByteArray) := do
  let parts := ((s.splitOn ";").map (·.trimAscii.toString)).filter (!·.isEmpty)
  if parts.isEmpty then throw "no pin given"
  parts.mapM fun p => do
    let h ← if p.startsWith "sha256//" then
        match Base64.decode (p.drop 8).toString with
        | some h => pure h
        | none => throw s!"not a pin (sha256// then base64): {p}"
      else match Hex.decode p with
        | some h => pure h
        | none => throw s!"not a pin (sha256//BASE64, or 64 hex digits): {p}"
    unless h.size == 32 do throw s!"not a SHA-256 pin (32 bytes): {p}"
    return h

/-- How a client checks the server. -/
inductive Trust where
  /-- The SHA-256 of the server key's `SubjectPublicKeyInfo` must be one of these. -/
  | pins (hashes : List ByteArray)
  /-- The server's certificate chain must lead to one of these certificates (DER), be valid now,
      and name the server. -/
  | anchors (certs : Array ByteArray)

/-- BearSSL's date: days since 1 January of year 0 (Gregorian), and seconds since midnight, for a
    time in seconds since 1970. -/
def x509Time (unix : Nat) : UInt32 × UInt32 := ((unix / 86400 + 719528).toUInt32, (unix % 86400).toUInt32)

/-- The current time, in seconds since 1970. -/
def unixNow : IO Nat := do return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val.toNat

/-- A client engine for `trust`. `now`: the time for certificate dates (seconds since 1970). -/
def clientEngine (serverName : String) (trust : Trust) (now : Nat) : IO TlsEngine := do
  let anchors := match trust with
    | .anchors a => a
    | .pins _ => #[]
  let (days, secs) := x509Time now
  tlsClientNew serverName anchors days secs (← Crypto.Random.bytes 32)

/-- The check made once the handshake is done, before any data is sent or accepted. With pins, the
    engine has accepted the server's key, and this is where it is checked; with anchors, the engine
    checked the chain during the handshake. -/
def Trust.verify (t : Trust) (e : TlsEngine) : IO (Except String Unit) := do
  match t with
  | .anchors _ => return .ok ()
  | .pins hs =>
    let some key := ServerKey.decode (← tlsServerKey e) | return .error "the server sent no usable key"
    match key.spki with
    | .error err => return .error s!"the server's key: {err}"
    | .ok spki =>
      let h := pinOfSpki spki
      if hs.any (· == h) then return .ok ()
      return .error s!"the server's key is not the pinned one (its pin is {showPin h})"

/-! ## A connection -/

/-- How a connection ended. -/
structure Ended where
  /-- The engine's error code (0: none). -/
  code : UInt32
  /-- Why the connection failed, if it did: a TLS error, or the server failing the client's check. -/
  failure : Option String
  /-- How it stopped. -/
  how : String
  deriving Inhabited

/-- One TLS connection, driven by its pump task. -/
structure Conn where
  /-- Plaintext received from the peer; closed when the connection ends. -/
  incoming : Std.CloseableChannel ByteArray
  /-- Plaintext to send to the peer; close it to end the connection. -/
  outgoing : Std.CloseableChannel ByteArray
  /-- Resolved when the pump stops. -/
  finished : IO.Promise Ended

inductive PumpEvent where
  | net (d : Option ByteArray)
  | app (d : Option ByteArray)
  | timeout

/-- Move bytes between `e`, `sock` and the channels of `c` until the connection ends. `verify` runs
    once, when the handshake is done and before any plaintext moves; if it fails, the connection is
    dropped. -/
def pump (e : TlsEngine) (sock : Socket.Client) (c : Conn) (closeWaitMs : Nat)
    (verify : TlsEngine → IO (Except String Unit)) : Async Unit := do
  let mut raw : ByteArray := .empty
  let mut rawOff := 0
  let mut out : ByteArray := .empty
  let mut outOff := 0
  let mut appClosed := false
  let mut closing := false
  let mut verified := false
  let mut failure : Option String := none
  let mut deadline : Option Nat := none
  let mut why := "the engine closed"
  try
    repeat
      -- Send every record the engine has ready (it may offer them in several pieces).
      let mut recs ← tlsTakeRecords e
      while !recs.isEmpty do
        sock.sendAll #[recs]
        recs ← tlsTakeRecords e
      let st ← tlsState e
      if has st stClosed then break
      if !verified && (has st stSendApp || has st stRecvApp) then
        match ← verify e with
        | .ok () => verified := true
        | .error msg =>
          failure := some msg
          why := "the server failed the check"
          break
      if has st stRecvApp then
        discard <| c.incoming.trySend (← tlsTakeApp e)
        continue
      if has st stRecvRec && rawOff < raw.size then
        let n := (← tlsPutRecords e raw rawOff.toUSize).toNat
        rawOff := rawOff + n
        if n > 0 then continue
      if has st stSendApp && outOff < out.size then
        let n := (← tlsPutApp e out outOff.toUSize).toNat
        outOff := outOff + n
        if outOff ≥ out.size then
          out := .empty
          outOff := 0
        tlsFlush e
        continue
      if appClosed && !closing && outOff ≥ out.size then
        if has st stSendApp then
          tlsClose e
          closing := true
          continue
        else
          why := "closed before the handshake finished"
          break
      let mut cases : Array (Selectable PumpEvent) := #[]
      if has st stRecvRec then
        cases := cases.push (.case (sock.recvSelector 16384) (fun d => pure (.net d)))
      if !appClosed then
        cases := cases.push (.case c.outgoing.recvSelector (fun d => pure (.app d)))
      if let some dl := deadline then
        let now ← IO.monoMsNow
        cases := cases.push (.case (← Selector.sleep (Std.Time.Millisecond.Offset.ofNat (dl - now)))
          (fun _ => pure .timeout))
      if cases.isEmpty then
        why := "nothing left to do"
        break
      match ← Selectable.one cases with
      | .net (some d) =>
        if d.isEmpty then
          why := "the peer closed the connection"
          break
        raw := raw.extract rawOff raw.size ++ d
        rawOff := 0
      | .net none =>
        why := "the peer closed the connection"
        break
      | .app (some d) =>
        out := out.extract outOff out.size ++ d
        outOff := 0
      | .app none =>
        appClosed := true
        deadline := some ((← IO.monoMsNow) + closeWaitMs)
      | .timeout =>
        why := "timed out while closing"
        break
  catch err =>
    why := s!"socket error: {err}"
  discard <| (c.incoming.close).toBaseIO
  try sock.shutdown catch _ => pure ()
  let code ← tlsLastError e
  let reason := failure <|> (if code != 0 then some (errorText code) else none)
  c.finished.resolve { code, failure := reason, how := why }

/-- Start a connection over `sock` with the engine `e` (the pump runs in the background). -/
def Conn.start (e : TlsEngine) (sock : Socket.Client) (closeWaitMs : Nat := 5000)
    (verify : TlsEngine → IO (Except String Unit) := fun _ => pure (.ok ())) : Async Conn := do
  let c : Conn := { incoming := ← Std.CloseableChannel.new, outgoing := ← Std.CloseableChannel.new,
                    finished := ← IO.Promise.new }
  background (pump e sock c closeWaitMs verify)
  return c

/-- Up to `expect` bytes of plaintext: waits for some, then takes what else is there. `none` once
    the connection has ended. -/
def Conn.recv (c : Conn) (expect : UInt64) : Async (Option ByteArray) := do
  match ← await (← c.incoming.recv) with
  | none => return none
  | some first =>
    let mut acc := first
    repeat
      if acc.size.toUInt64 ≥ expect then break
      match ← c.incoming.tryRecv with
      | some more => acc := acc ++ more
      | none => break
    return some acc

def Conn.send (c : Conn) (data : ByteArray) : Async Unit := do
  unless ← c.outgoing.trySend data do throw (IO.userError "TLS: the connection is closed")

/-- End the connection (flush, `close_notify`). -/
def Conn.close (c : Conn) : IO Unit := do
  discard <| (c.outgoing.close).toBaseIO

/-- Wait until the pump has stopped. -/
def Conn.wait (c : Conn) : Async Ended := do
  match ← await c.finished.result? with
  | some r => pure r
  | none => pure { code := 0, failure := none, how := "dropped" }

/-- How the connection ended, if it has. -/
def Conn.ended? (c : Conn) : BaseIO (Option Ended) := do
  if ← IO.hasFinished c.finished.result? then return c.finished.result?.get else return none

instance : Std.Http.Transport Conn where
  recv c expect := c.recv expect
  sendAll c data := for d in data do c.send d
  recvSelector c _ := c.incoming.recvSelector
  close c := c.close

/-! ## Server and client -/

/-- `Std.Http.Server.serve`, with each connection in TLS. The server is shut down as one from
    `Std.Http.Server.serve` is (`shutdown`, `waitShutdown`). A connection that fails in TLS is
    reported to the handler's `onFailure`. `closeWaitMs`: how long a closing connection waits for
    the client's `close_notify`. -/
def serve {σ : Type} [Std.Http.Server.Handler σ] (addr : Net.SocketAddress) (handler : σ)
    (creds : ServerCredentials) (config : Std.Http.Config := {}) (backlog : UInt32 := 1024)
    (closeWaitMs : Nat := 5000) : Async Std.Http.Server := do
  let listener ← Socket.Server.mk
  listener.bind addr
  listener.listen backlog
  listener.noDelay
  let srv ← Std.Http.Server.new config (some (← listener.getSockName))
  -- As `Std.Http.Server`'s (private) `frameCancellation`: count active connections, and signal
  -- shutdown when the last one ends after cancellation.
  let frame (action : ContextAsync Unit) : ContextAsync Unit := do
    srv.activeConnections.atomically (modify (· + 1))
    try action
    finally
      srv.activeConnections.atomically do
        modify (· - 1)
        if (← get) = 0 ∧ (← srv.context.isCancelled) then
          discard <| srv.shutdownPromise.send ()
  let run : ContextAsync Unit := frame do
    while true do
      let next ← Selectable.one #[
        .case listener.acceptSelector (fun x => pure (some x)),
        .case (← ContextAsync.doneSelector) (fun _ => pure none)]
      match next with
      | some sock =>
        ContextAsync.background (frame do
          try
            -- The client's address, for the handler (as `Std.Http.Server.serve` gives it).
            let extensions ← match (← EIO.toBaseIO sock.getPeerName) with
              | .ok a => pure (Std.Http.Extensions.empty.insert (Std.Http.Server.RemoteAddr.mk a))
              | .error _ => pure Std.Http.Extensions.empty
            let conn ← Conn.start (← serverEngine creds) sock closeWaitMs
            try Std.Http.Server.serveConnection conn handler config extensions
            finally conn.close
            -- A TLS failure (a bad handshake, a changed record) ends the connection quietly;
            -- report it as a connection error.
            if let some f := (← conn.wait).failure then
              Std.Http.Server.Handler.onFailure handler (IO.userError s!"TLS: {f}")
          catch err =>
            Std.Http.Server.Handler.onFailure handler err)
      | none => break
  background (run srv.context)
  return srv

/-- A TLS client connection over `sock` (already connected), checking the server with `trust`.
    `serverName` is sent as SNI and, with anchors, must be named by the certificate. -/
def connectOver (sock : Socket.Client) (serverName : String) (trust : Trust) (closeWaitMs : Nat := 1000) :
    Async Conn := do
  Conn.start (← clientEngine serverName trust (← unixNow)) sock closeWaitMs trust.verify

/-- Connect to `addr` over TLS, checking the server with `trust`. -/
def connect (addr : Net.SocketAddress) (serverName : String) (trust : Trust) : Async Conn := do
  let sock ← Socket.Client.mk
  sock.connect addr
  sock.noDelay
  connectOver sock serverName trust

/-- How to check a server, from the command line: `--server-pin` (pins as text) or `--server-ca` (a
    file of PEM certificates, at most 8). `none` if neither is given. -/
def trustOf (pin caFile : Option String) : IO (Option Trust) := do
  match pin, caFile with
  | some _, some _ => throw (IO.userError "give --server-pin or --server-ca, not both")
  | some p, none =>
    match parsePins p with
    | .ok hs => return some (.pins hs)
    | .error e => throw (IO.userError s!"--server-pin: {e}")
  | none, some f =>
    match parseCertificates (← IO.FS.readFile f) with
    | .ok certs =>
      if certs.size > 8 then throw (IO.userError s!"--server-ca {f}: at most 8 certificates")
      return some (.anchors certs)
    | .error e => throw (IO.userError s!"--server-ca {f}: {e}")
  | none, none => return none

/-- The pin of the server's own certificate (the first of its chain). -/
def ServerCredentials.pin (c : ServerCredentials) : String :=
  match certPin c.chain[0]! with
  | .ok h => showPin h
  | .error e => s!"(cannot compute the pin: {e})"

end LeanChat.Net.Tls
