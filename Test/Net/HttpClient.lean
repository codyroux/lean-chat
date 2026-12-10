import LeanChat.Net.HttpClient
import LeanChat.Client.Remote
import LeanChat.Server.Http
import Test.Framework
import Test.Server.Api

/-!
The HTTP client (Stage 17).

* `url`: parsing server URLs (schemes, hosts, ports, paths, everything refused), rendering, and
  putting API paths under a base path.
* `http-client`: the pure exchange: the request bytes written, and responses fed in whole, byte by
  byte, chunked, read to the end of the stream, interim `100`, without a body, truncated, malformed and
  over the size limit; the body stays within the limit every time (`Exchange.feed_bounded`).
* `http-client-tcp`: over real sockets: the typed API calls (`Client.Remote`) against the Stage 16
  server running in this process, and fake servers that never answer, answer slowly in pieces, hang up
  mid-body or send too much; a refused connection; `https://`.
* `http-client-process`: `lean-chat dev http-get`/`http-post` against `lean-chat-server` as separate
  processes.
-/

namespace LeanChat.Test.Net.HttpClient
open LeanChat LeanChat.Test LeanChat.Net
open LeanChat.Test.Unit.KeyGen (bob contains)
open LeanChat.Test.Protocol.Attacks (alice)
open LeanChat.Test.Server.Api (armoredMessage crlf serverExe)

def urlSuite : Suite := .mk "url" do
  let ok (s : String) : Option Url := (Url.parse s).toOption
  checkEq "http://127.0.0.1:8080" (ok "http://127.0.0.1:8080")
    (some { https := false, host := "127.0.0.1", port := 8080, target := "/" })
  checkEq "scheme and host are case-insensitive; the path is kept" (ok "HTTP://Chat.Example.ORG/base/")
    (some { https := false, host := "chat.example.org", port := 80, target := "/base/" })
  checkEq "https: port 443" (ok "https://h") (some { https := true, host := "h", port := 443, target := "/" })
  checkEq "a query without a path" (ok "http://h?x=1") (some { https := false, host := "h", port := 80, target := "/?x=1" })
  checkEq "render: the default port is omitted" ((ok "http://h:80/a").map Url.render) (some "http://h/a")
  checkEq "render: another port is kept" ((ok "https://h:8443").map Url.render) (some "https://h:8443/")
  for bad in ["ftp://h", "h:8080", "http://", "http://:80/", "http://user@h/", "http://user:pw@h/",
              "http://[::1]:8080/", "http://h:0", "http://h:65536", "http://h:x", "http://h:1:2",
              "http://h/a b", "http://h/#frag", "http://h_1/", "http://héllo/", "http://h/é"] do
    check s!"refused: {bad}" ((Url.parse bad) matches .error _)
  let base (s : String) : Url := (ok s).getD default
  checkEq "resolve under the root" (base "http://h:1" |>.resolve "/v1/health").target "/v1/health"
  checkEq "resolve under a base path" (base "http://h/chat/" |>.resolve "/v1/health").target "/chat/v1/health"
  checkEq "resolve: the base's query is dropped" (base "http://h/chat?x=1" |>.resolve "/v1/health").target "/chat/v1/health"
  checkEq "parseIPv4" ((parseIPv4 "10.0.0.255").map toString) (some "10.0.0.255")
  for bad in ["10.0.0", "10.0.0.256", "a.b.c.d", "1.2.3.4.5", ""] do
    check s!"parseIPv4 refuses {bad}" (parseIPv4 bad).isNone

/-! ## The exchange, without a network -/

def textOf (b : ByteArray) : String := String.fromUTF8! b

def getReq (target : String := "/v1/health") : Request :=
  { url := { https := false, host := "127.0.0.1", port := 8080, target } }

/-- Start an exchange and feed it `pieces`, then the end of the stream if `eof`. -/
def run (pieces : List String) (eof : Bool := false) (cfg : Config := {}) : Except String Exchange := do
  let (x, _) ← Exchange.start cfg (getReq)
  let x := pieces.foldl (fun x p => x.feed p.toUTF8 false) x
  return if eof then x.feed .empty true else x

def lines (ls : List String) : String := String.join (ls.map (· ++ crlf))

def okResponse (body : String) : String :=
  lines ["HTTP/1.1 201 Created", "Content-Type: application/json", s!"Content-Length: {body.utf8ByteSize}", ""] ++ body

/-- The response, or the error. -/
def outcome (r : Except String Exchange) : Except String (Nat × String) :=
  match r with
  | .error e => .error e
  | .ok x => match x.error, x.response? with
    | some e, _ => .error e
    | none, some resp => .ok (resp.status, textOf resp.body)
    | none, none => .error "not done"

def errorHas (r : Except String Exchange) (s : String) : Bool :=
  match outcome r with
  | .error e => contains e s
  | .ok _ => false

def bounded (r : Except String Exchange) : Bool :=
  match r with
  | .ok x => x.body.size ≤ x.limit
  | .error _ => true

def exchangeSuite : Suite := .mk "http-client" do
  -- The request.
  match Exchange.start {} (getReq) with
  | .ok (_, bytes) =>
    let t := textOf bytes
    check "GET: request line" (t.startsWith ("GET /v1/health HTTP/1.1" ++ crlf)) t
    check "GET: Host with the port" (contains t ("Host: 127.0.0.1:8080" ++ crlf)) t
    check "GET: Connection: close" (contains t ("Connection: close" ++ crlf)) t
    check "GET: User-Agent" (contains t ("User-Agent: lean-chat/" ++ LeanChat.version)) t
    check "GET: ends with the empty line" (t.endsWith (crlf ++ crlf)) t
  | .error e => check "GET request" false e
  let post : Request := { method := "POST", url := { https := false, host := "example.org", port := 80, target := "/v1/users" },
                          headers := [("Content-Type", "application/json")], body := "{\"a\":1}".toUTF8 }
  match Exchange.start {} post with
  | .ok (_, bytes) =>
    let t := textOf bytes
    check "POST: request line" (t.startsWith ("POST /v1/users HTTP/1.1" ++ crlf)) t
    check "POST: Host without the default port" (contains t ("Host: example.org" ++ crlf)) t
    check "POST: Content-Length and the body" (contains t ("Content-Length: 7" ++ crlf) && t.endsWith (crlf ++ crlf ++ "{\"a\":1}")) t
    check "POST: Content-Type" (contains t "Content-Type: application/json") t
  | .error e => check "POST request" false e
  check "a Host header from the caller is refused" ((Exchange.start {} { getReq with headers := [("host", "x")] }) matches .error _)
  check "a Content-Length header from the caller is refused" ((Exchange.start {} { getReq with headers := [("Content-Length", "1")] }) matches .error _)
  check "an invalid header is refused" ((Exchange.start {} { getReq with headers := [("Bad Name", "x")] }) matches .error _)
  check "an invalid method is refused" ((Exchange.start {} { getReq with method := "GE T" }) matches .error _)
  -- Responses.
  let resp := okResponse "{\"id\":12345}"
  checkEq "a whole response" (outcome (run [resp])) (.ok (201, "{\"id\":12345}"))
  checkEq "byte by byte" (outcome (run (resp.toList.map (String.singleton ·)))) (.ok (201, "{\"id\":12345}"))
  match run [resp] with
  | .ok x => match x.response? with
    | some r =>
      checkEq "header names in lower case" (r.headers.map (·.1)) ["content-type", "content-length"]
      checkEq "header? is case-insensitive" (r.header? "Content-TYPE") (some "application/json")
      checkEq "json" (r.json.toOption.bind fun j => (j.getObjValAs? Nat "id").toOption) (some 12345)
    | none => check "response" false
  | .error e => check "response" false e
  let chunked := lines ["HTTP/1.1 200 OK", "Transfer-Encoding: chunked", "", "3", "abc", "2", "de", "0", ""]
  checkEq "chunked" (outcome (run [chunked])) (.ok (200, "abcde"))
  checkEq "chunked, in pieces" (outcome (run (chunked.toList.map (String.singleton ·)))) (.ok (200, "abcde"))
  let toEof := lines ["HTTP/1.1 200 OK", ""] ++ "until the end"
  checkEq "no length: not done before the end of the stream" (outcome (run [toEof])) (.error "not done")
  checkEq "no length: the body is read to the end of the stream" (outcome (run [toEof] (eof := true))) (.ok (200, "until the end"))
  checkEq "interim 100, then the response" (outcome (run [lines ["HTTP/1.1 100 Continue", ""] ++ resp])) (.ok (201, "{\"id\":12345}"))
  checkEq "204: no body" (outcome (run [lines ["HTTP/1.1 204 No Content", ""]])) (.ok (204, ""))
  checkEq "Content-Length: 0" (outcome (run [lines ["HTTP/1.1 404 Not Found", "Content-Length: 0", ""]])) (.ok (404, ""))
  check "truncated, then the end of the stream: an error"
    (errorHas (run [String.ofList (resp.toList.take (resp.length - 3))] (eof := true)) "closed the connection")
  check "nothing at all: an error" (errorHas (run [] (eof := true)) "closed the connection")
  check "not HTTP: an error" (errorHas (run ["SMTP ready" ++ crlf ++ crlf]) "malformed")
  check "two Content-Length headers: an error"
    (errorHas (run [lines ["HTTP/1.1 200 OK", "Content-Length: 1", "Content-Length: 2", "", "x"]]) "malformed")
  -- The size limit.
  let small : Config := { maxResponseBytes := 10 }
  let big := String.ofList (List.replicate 100 'x')
  let cases : List (String × Except String Exchange) := [
    ("a declared length over the limit", run [okResponse big] (cfg := small)),
    ("chunks over the limit", run [lines ["HTTP/1.1 200 OK", "Transfer-Encoding: chunked", "", "8", "12345678", "8", "12345678", "0", ""]] (cfg := small)),
    ("read to the end over the limit", run [lines ["HTTP/1.1 200 OK", ""] ++ big] (eof := true) (cfg := small))]
  for (what, r) in cases do
    check s!"{what}: refused" (outcome r matches .error _) (toString (repr (outcome r)))
    check s!"{what}: the body kept is within the limit" (bounded r)
  checkEq "exactly the limit: accepted" (outcome (run [okResponse "0123456789"] (cfg := small))) (.ok (201, "0123456789"))

/-! ## Over real sockets -/

open Std Std.Async Std.Async.TCP in
/-- A one-connection fake server on `127.0.0.1`: reads the request head, then runs `reply`. -/
def fakeServer (reply : Socket.Client → Async Unit) : IO UInt16 := do
  let s ← Socket.Server.mk
  s.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
  s.listen 8
  let port := match ← s.getSockName with
    | .v4 a => a.port
    | .v6 a => a.port
  discard <| IO.asTask (prio := .dedicated) <| Async.block do
    let c ← s.accept
    let mut acc := ByteArray.empty
    while !contains (String.fromUTF8! acc) (crlf ++ crlf) do
      match ← c.recv? 4096 with
      | some d => if d.isEmpty then break else acc := acc ++ d
      | none => break
    reply c
  return port

def loopback (port : UInt16) (target : String := "/") : Url := { https := false, host := "127.0.0.1", port, target }

def tcpSuite : Suite := .mk "http-client-tcp" do
  -- The Stage 16 server, in this process.
  let (server, addr) ← Std.Async.Async.block (LeanChat.Server.start { port := 0, log := false })
  let port := match addr with
    | .v4 a => a.port
    | .v6 a => a.port
  try
    let srv : Client.Remote.Server := { url := loopback port }
    checkEq "health: the server's version" (← Client.Remote.health srv) LeanChat.version
    let a ← alice
    let b ← bob
    let fprA ← Client.Remote.register srv "alice" (OpenPGP.armorKey a.pub)
    checkEq "register: the lean-chat fingerprint" fprA (Protocol.Concrete.hexOf (Protocol.Concrete.fingerprint a.pub))
    discard <| Client.Remote.register srv "bob" (OpenPGP.armorKey b.pub)
    let taken ← try discard (Client.Remote.register srv "alice" (OpenPGP.armorKey b.pub)); pure ""
      catch e => pure (toString e)
    check "register a taken name: the server's refusal, with its status" (contains taken "taken" && contains taken "409") taken
    match ← Client.Remote.lookup srv "alice" with
    | some u => checkEq "lookup: alice's fingerprint" u.fingerprint fprA
    | none => check "lookup alice" false
    check "lookup of an unknown name: none" (← Client.Remote.lookup srv "nobody").isNone
    checkThrows "lookup of an invalid name is refused before sending" (Client.Remote.lookup srv "../x")
    let fprB := Protocol.Concrete.hexOf (Protocol.Concrete.fingerprint b.pub)
    let m1 ← armoredMessage a b.pub 1 "one"
    let m2 ← armoredMessage a b.pub 2 "two"
    let id1 ← Client.Remote.post srv fprB m1
    let id2 ← Client.Remote.post srv fprB m2
    checkEq "post: increasing ids" (id1, id2) (1, 2)
    let page ← Client.Remote.fetch srv b
    checkEq "fetch (signed by bob's key): both, oldest first" (page.messages.map (·.id), page.next) ([1, 2], 2)
    check "fetch: the message comes back as posted" ((page.messages.head?.map (·.message)) == some m1)
    let page ← Client.Remote.fetch srv b (after := 1) (limit := 1)
    checkEq "fetch after 1" (page.messages.map (·.id)) [2]
    checkEq "fetch after the last: empty" ((← Client.Remote.fetch srv b (after := 2)).messages.length) 0
    checkEq "delete up to 1 (signed): one deleted" (← Client.Remote.deleteUpto srv b 1) 1
    checkEq "then only message 2 is left" ((← Client.Remote.fetch srv b).messages.map (·.id)) [2]
    let bad ← try discard (Client.Remote.post srv fprB "hello"); pure "" catch e => pure (toString e)
    check "post a non-message: refused (400)" (contains bad "400") bad
    let base : Client.Remote.Server := { url := loopback port "/" }
    checkEq "a base URL with a trailing slash" (← Client.Remote.health base) LeanChat.version
  finally
    Std.Async.Async.block server.shutdown
  -- Fake servers.
  let quick : Config := { timeoutMs := 1500, connectTimeoutMs := 1500 }
  -- (The reply must keep using the socket: one that is no longer referenced is freed, which closes it.
  -- In Lean 4.36, a fake server's task that sleeps with `Std.Async.sleep` after using its socket, or that
  -- holds a connection on a timer after the client has gone, keeps the test process from exiting once
  -- `main` returns. So fake servers pause with `IO.sleep`, and the silent one waits for the client.)
  -- Never answers: reads until the client gives up and closes the connection.
  let silent ← fakeServer fun c => do
    repeat
      match ← c.recv? 4096 with
      | some d => if d.isEmpty then break
      | none => break
  let t0 ← IO.monoMsNow
  let r ← try discard (request quick { url := loopback silent }); pure "" catch e => pure (toString e)
  let took := (← IO.monoMsNow) - t0
  check "a server that never answers: timed out" (contains r "within") r
  check "timed out on time" (took < 4000) s!"{took} ms"
  let slow ← fakeServer fun c => do
    for piece in ["HTTP/1.1 200 OK" ++ crlf ++ "Transfer-Encoding: chunked" ++ crlf ++ crlf, "5" ++ crlf ++ "hello",
                  crlf ++ "6" ++ crlf ++ " world" ++ crlf, "0" ++ crlf ++ crlf] do
      c.send piece.toUTF8
      IO.sleep 50
  let r ← request quick { url := loopback slow }
  checkEq "a slow server, in pieces, chunked" (r.status, textOf r.body) (200, "hello world")
  let hangup ← fakeServer fun c => do
    c.send ("HTTP/1.1 200 OK" ++ crlf ++ "Content-Length: 100" ++ crlf ++ crlf ++ "only part").toUTF8
    c.shutdown
  let r ← try discard (request quick { url := loopback hangup }); pure "" catch e => pure (toString e)
  check "a server that hangs up mid-body: an error" (contains r "closed the connection") r
  let flood ← fakeServer fun c => do
    c.send ("HTTP/1.1 200 OK" ++ crlf ++ crlf).toUTF8
    for _ in [0:20] do c.send (ByteArray.mk (Array.replicate 1000 120))
    c.shutdown
  let r ← try discard (request { quick with maxResponseBytes := 5000 } { url := loopback flood }); pure ""
    catch e => pure (toString e)
  check "a server that sends too much: refused" (contains r "larger than 5000") r
  let r ← try discard (request quick { url := loopback 1 }); pure "" catch e => pure (toString e)
  check "nothing listening: cannot connect" (contains r "cannot connect") r
  let r ← try discard (request quick { url := { loopback 1 with https := true } }); pure "" catch e => pure (toString e)
  check "https:// without a pin or CA certificates: refused before connecting" (contains r "needs its key's pin") r

def clientExe : System.FilePath :=
  ".lake" / "build" / "bin" / (if System.Platform.isWindows then "lean-chat.exe" else "lean-chat")

def processSuite : Suite := .mk "http-client-process" do
  let child ← IO.Process.spawn { cmd := serverExe.toString, args := #["serve", "--port", "0", "--quiet"],
                                 stdout := .piped, stderr := .null, stdin := .null }
  let dir ← IO.FS.createTempDir
  try
    let line ← child.stdout.getLine
    let url := (String.ofList (line.toList.filter (!·.isWhitespace))).replace "lean-chat-serverlisteningon" ""
    check "the server announces its URL" (url.startsWith "http://127.0.0.1:") line
    let run (args : List String) : IO IO.Process.Output :=
      IO.Process.output { cmd := clientExe.toString, args := ("dev" :: args).toArray }
    let o ← run ["http-get", url ++ "/v1/health"]
    check "dev http-get /v1/health: exit 0, the JSON body" (o.exitCode == 0 && contains o.stdout "\"status\":\"ok\"") o.stdout
    let o ← run ["http-get", "-i", url ++ "/v1/users/nobody"]
    check "dev http-get -i of an unknown user: exit 1, status and headers shown"
      (o.exitCode == 1 && o.stdout.startsWith "HTTP 404" && contains o.stdout "content-type: application/json") o.stdout
    let a ← alice
    let body := (Lean.Json.mkObj [("name", "alice"), ("publicKey", OpenPGP.armorKey a.pub)]).compress
    IO.FS.writeFile (dir / "reg.json") body
    let o ← run ["http-post", url ++ "/v1/users", (dir / "reg.json").toString]
    check "dev http-post: register, exit 0" (o.exitCode == 0 && contains o.stdout "fingerprint") (o.stdout ++ o.stderr)
    let o ← run ["http-get", url ++ "/v1/users/alice", "-o", (dir / "alice.json").toString]
    check "dev http-get -o: written to the file" (o.exitCode == 0 && contains (← IO.FS.readFile (dir / "alice.json")) "publicKey")
    let o ← run ["http-get", "ftp://x"]
    check "dev http-get of a bad URL: exit 1" (o.exitCode == 1 && contains o.stderr "not an http") o.stderr
    let o ← run ["http-get"]
    checkEq "dev http-get without a URL: exit 2" o.exitCode 2
  finally
    child.kill
    discard child.wait
    IO.FS.removeDirAll dir

end LeanChat.Test.Net.HttpClient
