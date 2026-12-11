import LeanChat.Net.Tls
import LeanChat.Server.Http
import LeanChat.Client.Remote
import Test.Framework
import Test.Util
import Test.Server.Api
import Test.Protocol.Attacks
import Test.Client.Offline

/-!
TLS (Stages 20 and 21).

* `tls-credentials`: the PEM and DER reading of `Net.Tls`, on the fixtures of
  `scripts/gen-tls-fixtures.sh`: a P-256 key in PKCS #8 and in SEC1 (the same scalar), P-384, a chain of
  two with an RSA issuer, CRLF line endings. Refused, each with its reason: a key that is not the
  certificate's, a key on another curve, RSA keys, encrypted keys, no certificate, an unclosed block,
  bad base64. Every truncation of the certificate, and every changed byte of the key, is an error or a
  result, never a crash.
* `tls-pins`: pins against openssl's (the `*.pin` fixtures): of certificates (EC P-256, P-384, and the
  RSA CA); the `SubjectPublicKeyInfo` re-encoded from an RSA key is the certificate's, byte for byte;
  parsing pins (`sha256//` base64, hex, several, refusals); BearSSL's date.
* `tls-engine`: two BearSSL engines (client and server) connected in memory, no sockets: the
  handshake, plaintext both ways (also 100 KB, many records), the client's `close_notify`. Pins: the
  key the client captured re-encodes to the certificate's `SubjectPublicKeyInfo` (P-256, P-384) and
  passes its pin; another pin fails the check. Trust anchors: the self-signed certificate, and a chain
  with an RSA CA, are accepted for `localhost`; refused for another name, another anchor, a date after
  or before the certificate's validity. A record changed in transit: the receiver fails (bad MAC).
  Engines refused: an empty chain, a short seed, an unknown curve.
* `tls-server`: the lean-chat server over TLS in this process (`Net.Tls.serve`), reached by `Net.Tls`
  clients over TCP: health, registering a key, a 100 KB request and a response of many records (a
  mailbox of 40 messages), five clients at once, a client pinned to another key (no data, the reason),
  trust anchors. The HTTPS client (`Net.request` through `Client.Remote`): with the pin, with the CA
  (`https://localhost`), a wrong pin, the CA with an IP address as the name, no pin or CA, a plain HTTP
  client against the TLS server.
* `tls-process`: `lean-chat-server serve --tls-cert --tls-key` as a process: it announces `https://`
  and its pin (openssl's); `lean-chat dev http-get --server-pin`; `dev tls-pin`; curl with
  `--cacert` and with `--pinnedpubkey` given the server's pin, if `curl` is installed (skipped
  otherwise); argument errors.
-/

namespace LeanChat.Test.Net.Tls
open LeanChat LeanChat.Test LeanChat.Net.Tls LeanChat.Trust.FFI
open LeanChat.Test.Unit.KeyGen (contains)
open LeanChat.Test.Server.Api (serverExe jsonBody armoredMessage)
open LeanChat.Test.Protocol.Attacks (alice)
open LeanChat.OpenPGP LeanChat.Protocol.Concrete

def fixture (name : String) : IO String := IO.FS.readFile ("Test" / "Fixtures" / "tls" / name)

def creds (cert key : String) : IO (Except String ServerCredentials) := do
  return ServerCredentials.parse (← fixture cert) (← fixture key)

/-- A pin computed by openssl (`scripts/gen-tls-fixtures.sh`). -/
def pinFixture (name : String) : IO ByteArray := do
  match parsePins (← fixture name).trimAscii.toString with
  | .ok [h] => pure h
  | _ => throw (IO.userError s!"fixture {name}: not one pin")

def errOf {α : Type} : Except String α → String
  | .error e => e
  | .ok _ => "(no error)"

def credentialsSuite : Suite := .mk "tls-credentials" do
  match ← creds "cert.pem" "key.pem" with
  | .ok c =>
    checkEq "P-256 certificate and PKCS #8 key: curve, chain, issuer" (c.key.curve, c.chain.size, c.issuerRsa) (23, 1, false)
    checkEq "the scalar has 32 bytes, the point 65 (uncompressed)" (c.key.scalar.size, c.publicKey.point.size,
      c.publicKey.point.get! 0) (32, 65, 4)
    match ← creds "cert.pem" "key-sec1.pem" with
    | .ok c2 => check "the same key in SEC1 form: the same scalar" (c2.key.scalar == c.key.scalar)
    | .error e => check "SEC1 key" false e
    let crlf := (← fixture "key.pem").replace "\n" "\r\n"
    check "CRLF line endings" ((ServerCredentials.parse ((← fixture "cert.pem").replace "\n" "\r\n") crlf) matches .ok _)
  | .error e => check "P-256 certificate and key" false e
  match ← creds "p384-cert.pem" "p384-key.pem" with
  | .ok c => checkEq "P-384: curve, scalar, point" (c.key.curve, c.key.scalar.size, c.publicKey.point.size) (24, 48, 97)
  | .error e => check "P-384" false e
  match ← creds "chain.pem" "leaf-key.pem" with
  | .ok c => checkEq "a chain of two, issued by an RSA CA" (c.chain.size, c.issuerRsa) (2, true)
  | .error e => check "chain" false e
  for (cert, key, why, has) in [
      ("cert.pem", "other-key.pem", "a key that is not the certificate's", "does not belong"),
      ("p384-cert.pem", "key.pem", "a key on another curve", "not on the certificate's curve"),
      ("cert.pem", "rsa-key.pem", "an RSA key", "RSA"),
      ("cert.pem", "key-encrypted.pem", "an encrypted key", "encrypted"),
      ("key.pem", "key.pem", "no certificate", "no certificate"),
      ("cert.pem", "cert.pem", "no key", "no private key")] do
    let r ← creds cert key
    check s!"refused: {why}" (contains (errOf r) has) (errOf r)
  let cert ← fixture "cert.pem"
  check "refused: a block with no END line" (contains (errOf (pemBlocks ((cert.splitOn "-----END").head!))) "no END")
  check "refused: bad base64" (contains (errOf (pemBlocks "-----BEGIN CERTIFICATE-----\n!!!!\n-----END CERTIFICATE-----\n")) "base64")
  -- Every truncation of the certificate is an error; every changed byte of the key is handled.
  let some (_, der) := (pemBlocks cert).toOption.bind (·.head?) | check "the certificate's DER" false
  let truncated := (List.range der.size).filter fun n => (certPublicKey (der.extract 0 n)) matches .ok _
  checkEq "every truncation of the certificate: refused" truncated []
  let some (_, kder) := (pemBlocks (← fixture "key.pem")).toOption.bind (·.head?) | check "the key's DER" false
  let mut results := 0
  for i in [0:kder.size] do
    match parsePkcs8 (kder.set! i (kder.get! i ^^^ 0x41)) with
    | .ok _ | .error _ => results := results + 1
  checkEq "every changed byte of the key: an error or a key, no crash" results kder.size

/-! ## Pins -/

def pinsSuite : Suite := .mk "tls-pins" do
  for (cert, pin) in [("cert.pem", "cert.pin"), ("other-cert.pem", "other-cert.pin"), ("p384-cert.pem", "p384-cert.pin")] do
    let .ok certs := parseCertificates (← fixture cert) | check cert false
    checkEq s!"the pin of {cert} is openssl's" ((certPin certs[0]!).toOption.map showPin) (some (showPin (← pinFixture pin)))
  -- The RSA CA of chain.pem: its pin, and its key re-encoded.
  let .ok chain := parseCertificates (← fixture "chain.pem") | check "chain.pem" false
  let ca := chain[1]!
  checkEq "the pin of chain.pem's RSA CA is openssl's" ((certPin ca).toOption.map showPin) (some (showPin (← pinFixture "chain-ca.pin")))
  let rsaKey : Except String ServerKey := do
    let raw ← certSpki ca
    match ← derItems (← derOne raw tagSeq "spki") with
    | [_, bits] =>
      match ← derItems (← derOne (← bitString bits.body) tagSeq "rsa key") with
      | [n, e] => return .rsa n.body e.body
      | _ => throw "not an RSA key"
    | _ => throw "malformed"
  match rsaKey, certSpki ca with
  | .ok k, .ok raw =>
    checkEq "an RSA key re-encoded: the certificate's SubjectPublicKeyInfo, byte for byte"
      (k.spki.toOption.map (·.toList)) (some raw.toList)
  | _, _ => check "the RSA key" false
  -- Parsing pins.
  let h ← pinFixture "cert.pin"
  let other ← pinFixture "other-cert.pin"
  checkEq "sha256// base64" (parsePins (showPin h) |>.toOption.map (·.map (·.toList))) (some [h.toList])
  checkEq "64 hex digits" (parsePins (Hex.encode h) |>.toOption.map (·.map (·.toList))) (some [h.toList])
  checkEq "two pins (a change of key)" ((parsePins s!"{showPin h}; {showPin other}").toOption.map (·.length)) (some 2)
  for (text, why) in [("", "empty"), ("sha256//!!!", "not base64"), ("sha256//AAAA", "not 32 bytes"),
                      ("abcd", "short hex"), ("md5//AAAA", "another hash")] do
    check s!"refused: {why}" (parsePins text matches .error _)
  -- BearSSL's date.
  checkEq "1970-01-01 00:00 is day 719528 since year 0" (x509Time 0) (719528, 0)
  checkEq "2000-03-01 12:00:01" (x509Time 951912001) (719528 + 11017, 43201)

/-! ## Two engines in memory -/

/-- Move records both ways until neither engine has any to send; at most `rounds` times. -/
def shuttle (a b : TlsEngine) (rounds : Nat := 50) (tamper : ByteArray → ByteArray := id) : IO Unit := do
  for _ in [0:rounds] do
    let ra ← tlsTakeRecords a
    let rb ← tlsTakeRecords b
    if ra.isEmpty && rb.isEmpty then return
    let ra := tamper ra
    let mut off := 0
    while off < ra.size do
      let n := (← tlsPutRecords b ra off.toUSize).toNat
      if n == 0 then break
      off := off + n
    off := 0
    while off < rb.size do
      let n := (← tlsPutRecords a rb off.toUSize).toNat
      if n == 0 then break
      off := off + n

/-- Send `data` from `a` to `b` (shuttling as the buffers fill), and return what `b` received. -/
def transfer (a b : TlsEngine) (data : ByteArray) : IO ByteArray := do
  let mut off := 0
  let mut got := ByteArray.empty
  for _ in [0:10000] do
    if off < data.size then
      off := off + (← tlsPutApp a data off.toUSize).toNat
      tlsFlush a
    shuttle a b
    got := got ++ (← tlsTakeApp b)
    if off ≥ data.size && got.size ≥ data.size then break
  return got

def ready (e : TlsEngine) : IO Bool := return has (← tlsState e) stSendApp

/-- A handshake in memory between a server for `c` and a client for `trust`; the client engine. -/
def handshake (c : ServerCredentials) (name : String) (trust : Trust) (now : Option Nat := none) :
    IO (TlsEngine × TlsEngine) := do
  let srv ← serverEngine c
  let cli ← clientEngine name trust (now.getD (← unixNow))
  shuttle cli srv
  return (srv, cli)

def engineSuite : Suite := .mk "tls-engine" do
  let .ok c ← creds "cert.pem" "key.pem" | check "credentials" false
  let .ok p384 ← creds "p384-cert.pem" "p384-key.pem" | check "credentials" false
  let .ok rsaChain ← creds "chain.pem" "leaf-key.pem" | check "credentials" false
  let pin ← pinFixture "cert.pin"
  let otherPin ← pinFixture "other-cert.pin"
  let (srv, cli) ← handshake c "localhost" (.pins [pin])
  check "the handshake completes: both ready for data" ((← ready cli) && (← ready srv))
  checkEq "no errors" (← tlsLastError cli, ← tlsLastError srv) (0, 0)
  let hello := "hello over TLS".toUTF8
  checkEq "client to server" (← transfer cli srv hello).toList hello.toList
  checkEq "server to client" (← transfer srv cli "and back".toUTF8).toList "and back".toUTF8.toList
  let big := ByteArray.mk ((List.range 100000).map (fun i => (i % 251).toUInt8)).toArray
  checkEq "100 KB client to server (many records)" ((← transfer cli srv big) == big) true
  checkEq "100 KB server to client" ((← transfer srv cli big) == big) true
  -- The captured key and the pins.
  let spkiOf (e : TlsEngine) : IO (Option ByteArray) := do
    return (ServerKey.decode (← tlsServerKey e)).bind (·.spki.toOption)
  checkEq "the key the client captured: the certificate's SubjectPublicKeyInfo (P-256)"
    ((← spkiOf cli).map (·.toList)) ((certSpki c.chain[0]!).toOption.map (·.toList))
  check "the server engine reports no server key" (← tlsServerKey srv).isEmpty
  check "the pin check passes with the server's pin" ((← (Trust.pins [otherPin, pin]).verify cli) matches .ok ())
  match ← (Trust.pins [otherPin]).verify cli with
  | .error e =>
    IO.println s!"    another pin: {e}"
    check "another pin: the check fails, and says why" (contains e "not the pinned one" && contains e (showPin pin)) e
  | .ok () => check "another pin: the check fails" false
  let (_, cli384) ← handshake p384 "localhost" (.pins [← pinFixture "p384-cert.pin"])
  checkEq "P-384: the captured key re-encodes to the certificate's" ((← spkiOf cli384).map (·.toList))
    ((certSpki p384.chain[0]!).toOption.map (·.toList))
  check "P-384: the pin check passes" ((← (Trust.pins [← pinFixture "p384-cert.pin"]).verify cli384) matches .ok ())
  let fresh ← clientEngine "localhost" (.pins [pin]) (← unixNow)
  check "before the handshake, no server key" (← tlsServerKey fresh).isEmpty
  tlsClose cli
  shuttle cli srv
  check "close_notify: both closed, without error"
    (has (← tlsState cli) stClosed && has (← tlsState srv) stClosed && (← tlsLastError cli) == 0 && (← tlsLastError srv) == 0)
  -- Trust anchors.
  let (srvA, cliA) ← handshake c "localhost" (.anchors c.chain)
  check "trust anchor: the self-signed certificate, for localhost" ((← ready cliA) && (← ready srvA)) (errorText (← tlsLastError cliA))
  let (_, cliR) ← handshake rsaChain "localhost" (.anchors #[rsaChain.chain[1]!])
  check "trust anchor: an RSA CA, for its EC certificate" (← ready cliR) (errorText (← tlsLastError cliR))
  let year (y : Nat) : Nat := (y - 1970) * 31556952
  let .ok other ← creds "other-cert.pem" "other-key.pem" | check "credentials" false
  for (name, trust, now, code, why) in [
      ("example.org", Trust.anchors c.chain, none, (56 : UInt32), "another server name"),
      ("localhost", Trust.anchors other.chain, none, 62, "another anchor"),
      ("localhost", Trust.anchors c.chain, some (year 2300), 54, "a date after the certificate's validity"),
      ("localhost", Trust.anchors c.chain, some (year 1990), 54, "a date before it")] do
    let (_, cl) ← handshake c name trust now
    let e ← tlsLastError cl
    check s!"trust anchor, {why}: refused ({errorText code})" (has (← tlsState cl) stClosed && e == code) (errorText e)
  -- A record changed in transit, after the handshake.
  let (srv, cli) ← handshake c "localhost" (.pins [pin])
  discard <| tlsPutApp cli "secret".toUTF8 0
  tlsFlush cli
  shuttle cli srv (tamper := fun r => if r.size > 20 then r.set! 20 (r.get! 20 ^^^ 1) else r)
  let e ← tlsLastError srv
  IO.println s!"    a changed record: the server stops with {errorText e}"
  check "a record changed in transit: the server fails, shows nothing"
    (has (← tlsState srv) stClosed && e == 7 && (← tlsTakeApp srv).isEmpty) (errorText e)
  -- Engines refused.
  let seed ← Crypto.Random.bytes 32
  let refused (act : IO TlsEngine) : IO Bool := do
    match ← act.toBaseIO with
    | .ok _ => pure false
    | .error _ => pure true
  check "an empty certificate chain: refused" (← refused (tlsServerNew #[] 0 23 c.key.scalar seed))
  check "a short seed: refused" (← refused (tlsServerNew c.chain 0 23 c.key.scalar (seed.extract 0 16)))
  check "an unknown curve: refused" (← refused (tlsServerNew c.chain 0 29 c.key.scalar seed))
  check "a trust anchor that is not a certificate: refused" (← refused (tlsClientNew "x" #["junk".toUTF8] 0 0 seed))

/-! ## The server over TLS, in this process -/

def crlf : String := String.ofList ['\r', '\n']

def request (method target : String) (body : String := "") : ByteArray :=
  (s!"{method} {target} HTTP/1.1{crlf}Host: localhost{crlf}Connection: close{crlf}" ++
   s!"Content-Length: {body.utf8ByteSize}{crlf}{crlf}{body}").toUTF8

/-- Send a request over a new TLS connection checking the server with `trust`; the whole response
    (until the server closes), and how the connection ended. -/
def tlsRequest (port : UInt16) (trust : Trust) (req : ByteArray) : IO (String × Ended) := do
  Std.Async.Async.block do
    let conn ← connect (.v4 ⟨.ofParts 127 0 0 1, port⟩) "localhost" trust
    conn.send req
    let mut acc := ByteArray.empty
    repeat
      match ← conn.recv 65536 with
      | some d => acc := acc ++ d
      | none => break
    conn.close
    pure (String.fromUTF8! acc, ← conn.wait)

def portOf (addr : Std.Net.SocketAddress) : UInt16 :=
  match addr with
  | .v4 a => a.port
  | .v6 a => a.port

/-- `GET /v1/health` with `Client.Remote` at `url`, checking the server with `trust`. -/
def health (url : String) (trust : Option Trust) : IO (Except String String) := do
  match Client.Remote.Server.parse url with
  | .error e => return .error e
  | .ok srv =>
    match ← (Client.Remote.health { srv with http := { srv.http with tls := trust } }).toBaseIO with
    | .ok v => return .ok v
    | .error e => return .error (toString e)

def serverSuite : Suite := .mk "tls-server" do
  let .ok c ← creds "cert.pem" "key.pem" | check "credentials" false
  let pin := Trust.pins [← pinFixture "cert.pin"]
  let otherPin := Trust.pins [← pinFixture "other-cert.pin"]
  -- The handler records the client address each registration is counted by (Stage 50).
  let seen ← IO.mkRef ([] : List String)
  let h ← LeanChat.Server.Handler.new { port := 0, log := false, tls := some c }
  let h := { h with onPrepared := some fun p => match p with
    | .register client _ => seen.modify (· ++ [client])
    | _ => pure () }
  let (server, addr) ← Std.Async.Async.block h.serve
  let port := portOf addr
  try
    let (r, ended) ← tlsRequest port pin (request "GET" "/v1/health")
    check "GET /v1/health over TLS: 200" (r.startsWith "HTTP/1.1 200" && contains r "\"status\":\"ok\"") r
    check "the connection ends cleanly (close_notify)" (ended.code == 0 && ended.failure.isNone) ended.how
    let a ← alice
    let (r, _) ← tlsRequest port pin (request "POST" "/v1/users"
      (jsonBody [("name", "alice"), ("publicKey", armorKey a.pub)]))
    check "register over TLS: 201" (r.startsWith "HTTP/1.1 201") r
    checkEq "over TLS too, the server counts registrations by the client's address (Stage 50)"
      (← seen.get) ["127.0.0.1"]
    -- A 100 KB request body: refused by the API (not a message), but read whole first.
    let (r, _) ← tlsRequest port pin (request "POST" s!"/v1/mailbox/{hexOf (fingerprint a.pub)}"
      (jsonBody [("message", String.ofList (List.replicate 100000 'x'))]))
    check "a 100 KB request over TLS: read, and answered (400, not a message)" (r.startsWith "HTTP/1.1 400") r
    -- A response of many records: a mailbox of 40 messages.
    let box := hexOf (fingerprint a.pub)
    for i in [0:40] do
      let m ← armoredMessage a a.pub (100 + i) s!"message {i}"
      discard <| tlsRequest port pin (request "POST" s!"/v1/mailbox/{box}" (jsonBody [("message", m)]))
    -- Stage 49: the read is signed by the mailbox key over a challenge.
    let (rc, _) ← tlsRequest port pin (request "POST" s!"/v1/mailbox/{box}/challenge")
    let nonce := ((Lean.Json.parse ((rc.splitOn "\r\n\r\n").getLastD "")).toOption.bind fun j =>
      (j.getObjValAs? String "nonce").toOption).bind Hex.decode
    let acc := match nonce.map fun n => Protocol.accessBy a LeanChat.Test.Server.Api.now
        { nonce := n.toList, mailbox := fingerprint a.pub, action := .read,
          audience := Protocol.audienceOf s!"https://127.0.0.1:{port}" } with
      | some (.ok sm) => hexOf sm.serialize
      | _ => ""
    let (r, _) ← tlsRequest port pin (request "POST" s!"/v1/mailbox/{box}/read"
      (jsonBody [("access", acc), ("limit", 100)]))
    check "a response of more than 16 KB (several records): whole" (r.startsWith "HTTP/1.1 200" &&
      r.utf8ByteSize > 20000 && contains r "\"next\":40") s!"{r.utf8ByteSize} bytes"
    -- Five clients at once.
    let tasks ← (List.range 5).mapM fun _ =>
      IO.asTask (tlsRequest port pin (request "GET" "/v1/health")) (prio := .dedicated)
    let mut good := 0
    for t in tasks do
      if let .ok (r, _) := t.get then if r.startsWith "HTTP/1.1 200" then good := good + 1
    checkEq "five clients at once: five answers" good 5
    -- Another pin: nothing is sent or shown, and the reason is given.
    let (r, ended) ← tlsRequest port otherPin (request "GET" "/v1/health")
    check "a client with another pin: no data either way, the reason given"
      (r.isEmpty && (ended.failure.map (contains · "not the pinned one")).getD false) s!"{r} / {ended.failure}"
    let (r, _) ← tlsRequest port (.anchors c.chain) (request "GET" "/v1/health")
    check "a client with the certificate as trust anchor: 200" (r.startsWith "HTTP/1.1 200") r
    -- The HTTPS client.
    let url := s!"https://127.0.0.1:{port}"
    check "the HTTPS client, with the pin" ((← health url (some pin)) matches .ok _) (errOf (← health url (some pin)))
    check "the HTTPS client, with the CA, at https://localhost" ((← health s!"https://localhost:{port}" (some (.anchors c.chain))) matches .ok _)
      (errOf (← health s!"https://localhost:{port}" (some (.anchors c.chain))))
    let e := errOf (← health url (some otherPin))
    check "the HTTPS client, another pin: refused, with the reason" (contains e "TLS: the server's key is not the pinned one") e
    let e := errOf (← health url (some (.anchors c.chain)))
    check "the HTTPS client, the CA with an IP address as the name: refused (the certificate names localhost)"
      (contains e "not for this server name") e
    let e := errOf (← health url none)
    check "the HTTPS client, no pin or CA: refused before connecting" (contains e "needs its key's pin") e
    check "a plain HTTP client against the TLS server: no answer" ((← health s!"http://127.0.0.1:{port}" none) matches .error _)
  finally
    Std.Async.Async.block server.shutdown

/-! ## As a process -/

def processSuite : Suite := .mk "tls-process" do
  let dir : System.FilePath := "Test" / "Fixtures" / "tls"
  let pinText := showPin (← pinFixture "cert.pin")
  let child ← IO.Process.spawn {
    cmd := serverExe.toString
    args := #["serve", "--port", "0", "--quiet", "--tls-cert", (dir / "cert.pem").toString,
              "--tls-key", (dir / "key.pem").toString]
    stdout := .piped, stderr := .null, stdin := .null }
  try
    let line ← child.stdout.getLine
    check "it announces an https:// address" (line.startsWith "lean-chat-server listening on https://127.0.0.1:") line
    let pinLine ← child.stdout.getLine
    check "and its pin, openssl's" (contains pinLine s!"--server-pin '{pinText}'") pinLine
    let port := (((line.trimAscii.toString.splitOn ":").getLast?.bind String.toNat?).getD 0).toUInt16
    let lc (args : Array String) := IO.Process.output { cmd := LeanChat.Test.Client.Offline.exe.toString, args }
    let o ← lc #["dev", "http-get", "--server-pin", pinText, s!"https://127.0.0.1:{port}/v1/health"]
    check "lean-chat dev http-get --server-pin: the health answer" (o.exitCode == 0 && contains o.stdout "\"status\":\"ok\"")
      s!"exit {o.exitCode}: {o.stdout}{o.stderr}"
    let o ← lc #["dev", "http-get", "--server-pin", showPin (← pinFixture "other-cert.pin"), s!"https://127.0.0.1:{port}/v1/health"]
    check "dev http-get with another pin: refused" (o.exitCode == 1 && contains o.stderr "not the pinned one") o.stderr
    let o ← lc #["dev", "tls-pin", (dir / "cert.pem").toString]
    checkEq "lean-chat dev tls-pin cert.pem: openssl's pin" o.stdout.trimAscii.toString pinText
    let curl ← (IO.Process.output { cmd := "curl", args := #["--version"] }).toBaseIO
    match curl with
    | .ok o =>
      if o.exitCode == 0 then
        let curlGet (extra : Array String) := IO.Process.output {
          cmd := "curl"
          args := #["-sS", "--max-time", "20", "--ssl-no-revoke"] ++ extra ++ #[s!"https://localhost:{port}/v1/health"] }
        let o ← curlGet #["--cacert", (dir / "cert.pem").toString]
        check "curl --cacert cert.pem: the health answer" (o.exitCode == 0 && contains o.stdout "\"status\":\"ok\"")
          s!"exit {o.exitCode}: {o.stdout}{o.stderr}"
        let o ← curlGet #["--cacert", (dir / "other-cert.pem").toString]
        check "curl trusting another certificate: refused" (o.exitCode != 0) s!"exit {o.exitCode}"
        let o ← curlGet #["-k", "--pinnedpubkey", pinText]
        check "curl --pinnedpubkey with the server's pin: accepted (the same pin format)"
          (o.exitCode == 0 && contains o.stdout "\"status\":\"ok\"") s!"exit {o.exitCode}: {o.stdout}{o.stderr}"
      else IO.println "    curl: not usable, skipped"
    | .error _ => IO.println "    curl: not installed, skipped"
  finally
    child.kill
    discard child.wait
  let run (args : Array String) := IO.Process.output { cmd := serverExe.toString, args := #["serve"] ++ args }
  let o ← run #["--tls-cert", (dir / "cert.pem").toString]
  check "--tls-cert without --tls-key: usage error" (o.exitCode == 2 && contains o.stderr "go together") o.stderr
  let o ← run #["--port", "0", "--tls-cert", (dir / "cert.pem").toString, "--tls-key", (dir / "other-key.pem").toString]
  check "a key that is not the certificate's: refused at startup" (o.exitCode == 1 && contains o.stderr "does not belong") o.stderr
  let o ← run #["--port", "0", "--tls-cert", (dir / "cert.pem").toString, "--tls-key", (dir / "missing.pem").toString]
  check "a missing key file: refused at startup" (o.exitCode == 1) o.stderr

end LeanChat.Test.Net.Tls
