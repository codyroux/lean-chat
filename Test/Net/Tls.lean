import LeanChat.Net.Tls
import LeanChat.Server.Http
import LeanChat.Client.Remote
import Test.Framework
import Test.Util
import Test.Server.Api
import Test.Protocol.Attacks

/-!
TLS (Stage 20).

* `tls-credentials`: the PEM and DER reading of `Net.Tls`, on the fixtures of
  `scripts/gen-tls-fixtures.sh`: a P-256 key in PKCS #8 and in SEC1 (the same scalar), P-384, a chain of
  two with an RSA issuer, CRLF line endings. Refused, each with its reason: a key that is not the
  certificate's, a key on another curve, RSA keys, encrypted keys, no certificate, an unclosed block,
  bad base64. Every truncation of the certificate, and every changed byte of the key, is an error or a
  result, never a crash.
* `tls-engine`: two BearSSL engines (client and server) connected in memory, no sockets: the
  handshake, plaintext both ways (also 100 KB, many records), the client's `close_notify`. A client
  pinned to another key: the handshake fails (both engines closed, an error). A record changed in
  transit: the receiver fails (bad MAC). Engines refused: an empty chain, a short seed, an unknown
  curve.
* `tls-server`: the lean-chat server over TLS in this process (`Net.Tls.serve`), reached by `Net.Tls`
  clients over TCP: health, registering a key, a 100 KB request and a response of many records (a
  mailbox of 40 messages), five clients at once, a client pinned to another key (refused), a plain
  HTTP client (no answer).
* `tls-process`: `lean-chat-server serve --tls-cert --tls-key` as a process: it announces `https://`;
  a pinned client; `curl --cacert` if `curl` is installed (skipped otherwise); argument errors.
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

def engineSuite : Suite := .mk "tls-engine" do
  let .ok c ← creds "cert.pem" "key.pem" | check "credentials" false
  let .ok other ← creds "other-cert.pem" "other-key.pem" | check "credentials" false
  let srv ← serverEngine c
  let cli ← clientEngine "localhost" c.publicKey
  shuttle cli srv
  check "the handshake completes: both ready for data" ((← ready cli) && (← ready srv))
  checkEq "no errors" (← tlsLastError cli, ← tlsLastError srv) (0, 0)
  let hello := "hello over TLS".toUTF8
  checkEq "client to server" (← transfer cli srv hello).toList hello.toList
  checkEq "server to client" (← transfer srv cli "and back".toUTF8).toList "and back".toUTF8.toList
  let big := ByteArray.mk ((List.range 100000).map (fun i => (i % 251).toUInt8)).toArray
  checkEq "100 KB client to server (many records)" ((← transfer cli srv big) == big) true
  checkEq "100 KB server to client" ((← transfer srv cli big) == big) true
  tlsClose cli
  shuttle cli srv
  check "close_notify: both closed, without error"
    (has (← tlsState cli) stClosed && has (← tlsState srv) stClosed && (← tlsLastError cli) == 0 && (← tlsLastError srv) == 0)
  -- A client pinned to another key.
  let srv ← serverEngine c
  let cli ← clientEngine "localhost" other.publicKey
  shuttle cli srv
  let e ← tlsLastError cli
  IO.println s!"    pinned to another key: the client stops with {errorText e}"
  check "pinned to another key: the client fails, with an error" (has (← tlsState cli) stClosed && e != 0) (errorText e)
  check "and the server does not reach the data phase" (!(← ready srv) || has (← tlsState srv) stClosed)
  -- A record changed in transit, after the handshake.
  let srv ← serverEngine c
  let cli ← clientEngine "localhost" c.publicKey
  shuttle cli srv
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
  check "a client with an empty pinned key: refused" (← refused (tlsClientNew "x" 23 .empty seed))

/-! ## The server over TLS, in this process -/

def crlf : String := String.ofList ['\r', '\n']

def request (method target : String) (body : String := "") : ByteArray :=
  (s!"{method} {target} HTTP/1.1{crlf}Host: localhost{crlf}Connection: close{crlf}" ++
   s!"Content-Length: {body.utf8ByteSize}{crlf}{crlf}{body}").toUTF8

/-- Send a request over a new TLS connection pinned to `pin`; the whole response (until the server
    closes), and the connection's error code. -/
def tlsRequest (port : UInt16) (pin : EcPublicKey) (req : ByteArray) : IO (String × UInt32) := do
  Std.Async.Async.block do
    let conn ← connect (.v4 ⟨.ofParts 127 0 0 1, port⟩) "localhost" pin
    conn.send req
    let mut acc := ByteArray.empty
    repeat
      match ← conn.recv 65536 with
      | some d => acc := acc ++ d
      | none => break
    conn.close
    let (code, _) ← conn.wait
    pure (String.fromUTF8! acc, code)

def portOf (addr : Std.Net.SocketAddress) : UInt16 :=
  match addr with
  | .v4 a => a.port
  | .v6 a => a.port

def serverSuite : Suite := .mk "tls-server" do
  let .ok c ← creds "cert.pem" "key.pem" | check "credentials" false
  let .ok other ← creds "other-cert.pem" "other-key.pem" | check "credentials" false
  let (server, addr) ← Std.Async.Async.block (LeanChat.Server.start { port := 0, log := false, tls := some c })
  let port := portOf addr
  try
    let (r, code) ← tlsRequest port c.publicKey (request "GET" "/v1/health")
    check "GET /v1/health over TLS: 200" (r.startsWith "HTTP/1.1 200" && contains r "\"status\":\"ok\"") r
    checkEq "the connection ends cleanly (close_notify)" code 0
    let a ← alice
    let (r, _) ← tlsRequest port c.publicKey (request "POST" "/v1/users"
      (jsonBody [("name", "alice"), ("publicKey", armorKey a.pub)]))
    check "register over TLS: 201" (r.startsWith "HTTP/1.1 201") r
    -- A 100 KB request body: refused by the API (not a message), but read whole first.
    let (r, _) ← tlsRequest port c.publicKey (request "POST" s!"/v1/mailbox/{hexOf (fingerprint a.pub)}"
      (jsonBody [("message", String.ofList (List.replicate 100000 'x'))]))
    check "a 100 KB request over TLS: read, and answered (400, not a message)" (r.startsWith "HTTP/1.1 400") r
    -- A response of many records: a mailbox of 40 messages.
    let box := hexOf (fingerprint a.pub)
    for i in [0:40] do
      let m ← armoredMessage a a.pub (100 + i) s!"message {i}"
      discard <| tlsRequest port c.publicKey (request "POST" s!"/v1/mailbox/{box}" (jsonBody [("message", m)]))
    let (r, _) ← tlsRequest port c.publicKey (request "GET" s!"/v1/mailbox/{box}?limit=100")
    check "a response of more than 16 KB (several records): whole" (r.startsWith "HTTP/1.1 200" &&
      r.utf8ByteSize > 20000 && contains r "\"next\":40") s!"{r.utf8ByteSize} bytes"
    -- Five clients at once.
    let tasks ← (List.range 5).mapM fun _ =>
      IO.asTask (tlsRequest port c.publicKey (request "GET" "/v1/health")) (prio := .dedicated)
    let mut good := 0
    for t in tasks do
      if let .ok (r, _) := t.get then if r.startsWith "HTTP/1.1 200" then good := good + 1
    checkEq "five clients at once: five answers" good 5
    -- A client pinned to another key.
    let (r, code) ← tlsRequest port other.publicKey (request "GET" "/v1/health")
    check "a client pinned to another key: no answer, a TLS error" (r.isEmpty && code != 0) s!"{r} / {errorText code}"
    -- A plain HTTP client.
    let plain ← (do
      let srv ← match LeanChat.Client.Remote.Server.parse s!"http://127.0.0.1:{port}" with
        | .ok s => pure s
        | .error e => throw (IO.userError e)
      LeanChat.Client.Remote.health srv : IO String).toBaseIO
    check "a plain HTTP client: no answer" (plain matches .error _)
  finally
    Std.Async.Async.block server.shutdown

/-! ## As a process -/

def processSuite : Suite := .mk "tls-process" do
  let dir : System.FilePath := "Test" / "Fixtures" / "tls"
  let .ok c ← creds "cert.pem" "key.pem" | check "credentials" false
  let child ← IO.Process.spawn {
    cmd := serverExe.toString
    args := #["serve", "--port", "0", "--quiet", "--tls-cert", (dir / "cert.pem").toString,
              "--tls-key", (dir / "key.pem").toString]
    stdout := .piped, stderr := .null, stdin := .null }
  try
    let line ← child.stdout.getLine
    check "it announces an https:// address" (line.startsWith "lean-chat-server listening on https://127.0.0.1:") line
    let port := (((line.trimAscii.toString.splitOn ":").getLast?.bind String.toNat?).getD 0).toUInt16
    let (r, _) ← tlsRequest port c.publicKey (request "GET" "/v1/health")
    check "a pinned client: 200" (r.startsWith "HTTP/1.1 200") r
    let curl ← (IO.Process.output { cmd := "curl", args := #["--version"] }).toBaseIO
    match curl with
    | .ok o =>
      if o.exitCode == 0 then
        let o ← IO.Process.output { cmd := "curl", args := #["-sS", "--max-time", "20", "--ssl-no-revoke",
          "--cacert", (dir / "cert.pem").toString, s!"https://localhost:{port}/v1/health"] }
        check "curl --cacert cert.pem: the health answer" (o.exitCode == 0 && contains o.stdout "\"status\":\"ok\"")
          s!"exit {o.exitCode}: {o.stdout}{o.stderr}"
        let o ← IO.Process.output { cmd := "curl", args := #["-sS", "--max-time", "20", "--ssl-no-revoke",
          "--cacert", (dir / "other-cert.pem").toString, s!"https://localhost:{port}/v1/health"] }
        check "curl trusting another certificate: refused" (o.exitCode != 0) s!"exit {o.exitCode}"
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
