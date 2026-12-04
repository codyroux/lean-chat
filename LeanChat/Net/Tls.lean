import Std.Http
import LeanChat.Trust.FFI
import LeanChat.Crypto.Random
import LeanChat.Util.Base64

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

/-- A client engine that accepts only the server key `pin`. -/
def clientEngine (serverName : String) (pin : EcPublicKey) : IO TlsEngine := do
  tlsClientNew serverName pin.curve pin.point (← Crypto.Random.bytes 32)

/-- A BearSSL error code, in words. -/
def errorText (code : UInt32) : String :=
  let names : List (UInt32 × String) := [
    (0, "none"), (3, "unsupported TLS version"), (4, "bad TLS version"), (7, "bad record MAC (data changed)"),
    (8, "no randomness"), (9, "unknown record type"), (10, "unexpected message"),
    (14, "bad handshake message"), (16, "no common cipher suite"), (24, "bad Finished message"),
    (26, "unsupported algorithm"),
    (27, "bad signature (from a client with a pinned key: the server's key is not the pinned one)"),
    (31, "I/O error"), (62, "the certificate is not trusted"),
    (56, "the certificate is not for this server name"),
    (54, "the certificate has expired")]
  if code ≥ 512 then s!"sent fatal alert {code - 512}"
  else if code ≥ 256 then s!"the peer sent fatal alert {code - 256}"
  else match names.lookup code with
    | some n => s!"{n} (BearSSL error {code})"
    | none => s!"BearSSL error {code}"

/-! ## A connection -/

/-- One TLS connection, driven by its pump task. -/
structure Conn where
  /-- Plaintext received from the peer; closed when the connection ends. -/
  incoming : Std.CloseableChannel ByteArray
  /-- Plaintext to send to the peer; close it to end the connection. -/
  outgoing : Std.CloseableChannel ByteArray
  /-- Resolved when the pump stops: the engine's error code (0: none) and how it stopped. -/
  finished : IO.Promise (UInt32 × String)

inductive PumpEvent where
  | net (d : Option ByteArray)
  | app (d : Option ByteArray)
  | timeout

/-- Move bytes between `e`, `sock` and the channels of `c` until the connection ends. -/
def pump (e : TlsEngine) (sock : Socket.Client) (c : Conn) (closeWaitMs : Nat) : Async Unit := do
  let mut raw : ByteArray := .empty
  let mut rawOff := 0
  let mut out : ByteArray := .empty
  let mut outOff := 0
  let mut appClosed := false
  let mut closing := false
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
  c.finished.resolve ((← tlsLastError e), why)

/-- Start a connection over `sock` with the engine `e` (the pump runs in the background). -/
def Conn.start (e : TlsEngine) (sock : Socket.Client) (closeWaitMs : Nat := 5000) : Async Conn := do
  let c : Conn := { incoming := ← Std.CloseableChannel.new, outgoing := ← Std.CloseableChannel.new,
                    finished := ← IO.Promise.new }
  background (pump e sock c closeWaitMs)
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

/-- Wait until the pump has stopped: the engine's error code (0: none) and how it stopped. -/
def Conn.wait (c : Conn) : Async (UInt32 × String) := do
  match ← await c.finished.result? with
  | some r => pure r
  | none => pure (0, "dropped")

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
            let conn ← Conn.start (← serverEngine creds) sock closeWaitMs
            try Std.Http.Server.serveConnection conn handler config
            finally conn.close
            -- A TLS failure (a bad handshake, a changed record) ends the connection quietly;
            -- report it as a connection error.
            let (code, _) ← conn.wait
            if code != 0 then
              Std.Http.Server.Handler.onFailure handler (IO.userError s!"TLS: {errorText code}")
          catch err =>
            Std.Http.Server.Handler.onFailure handler err)
      | none => break
  background (run srv.context)
  return srv

/-- Connect to `addr` over TLS, accepting only the server key `pin`. `serverName` is sent as SNI. -/
def connect (addr : Net.SocketAddress) (serverName : String) (pin : EcPublicKey) : Async Conn := do
  let sock ← Socket.Client.mk
  sock.connect addr
  sock.noDelay
  Conn.start (← clientEngine serverName pin) sock

end LeanChat.Net.Tls
