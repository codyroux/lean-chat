import LeanChat.Server.Http
import Test.Framework
import Test.Util
import Test.Unit.KeyGen
import Test.Protocol.Attacks

/-!
The server (Stage 16).

* `server-api`: the pure `Server.route`: registration (taken names, invalid names, keys that are not
  keys or cannot be used), lookup, posting (fingerprints, messages that are not lean-chat messages, size
  limit), fetching (order, `after`, `limit`, `next`, separate mailboxes), health, 404 and 405.
* `server-http`: the same handler behind `Std.Http.Server`'s HTTP/1.1 parser, over an in-memory
  connection: status lines, JSON bodies, a body over the limit (413), keep-alive.
* `server-process`: `lean-chat-server serve --port 0` as a separate process, reached over TCP.
-/

namespace LeanChat.Test.Server.Api
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Server
open LeanChat.Test.Unit.KeyGen (bob contains)
open LeanChat.Test.Protocol.Attacks (alice carol text idOf orThrow)

def t0 : Nat := LeanChat.Test.Unit.KeyGen.created

def now : Nat := t0 + 86400

def jsonBody (fields : List (String × Lean.Json)) : String := (Lean.Json.mkObj fields).compress

def errOf (r : Response) : String := (r.body.getObjValAs? String "error").toOption.getD ""

/-- Run requests in order from `st`. -/
def runAll (st : State) (reqs : List Server.Request) : State × List Response :=
  reqs.foldl (fun (st, acc) req => let (st', r) := route now st req; (st', acc ++ [r])) (st, [])

def armoredMessage (from_ : SecretKeyBlock) (to : KeyBlock) (n : Nat) (body : String) : IO String := do
  let w ← orThrow "compose" (compose from_ to (idOf n) 0 t0 (← EncryptionRandomness.generate) (text body))
  return Armor.encode { kind := .message, data := Bytes.ofList w }

def apiSuite : Suite := .mk "server-api" do
  let a ← alice
  let b ← bob
  let reg (name : String) (key : String) : Server.Request :=
    { method := "POST", target := "/v1/users", body := jsonBody [("name", name), ("publicKey", key)] }
  let (st, rs) := runAll {} [
    reg "alice" (armorKey a.pub),
    reg "alice" (armorKey b.pub),
    reg "bob" (armorKey b.pub),
    reg "../etc" (armorKey b.pub),
    reg "carol" "not a key",
    reg "carol" (armorKey { b.pub with subkeys := [] }),
    { method := "POST", target := "/v1/users", body := "{" },
    { method := "POST", target := "/v1/users", body := jsonBody [("name", "x")] },
    reg "bobby" (armorKey b.pub)]
  checkEq "register alice: 201" (rs.map (·.status)) [201, 409, 201, 400, 400, 400, 400, 400, 409]
  check "register a key already registered under another name: refused"
    (contains (errOf (rs.getD 8 (failure 0 ""))) "already registered, as 'bob'")
  checkEq "register: the fingerprint returned is the lean-chat fingerprint"
    ((rs.head?.bind fun r => (r.body.getObjValAs? String "fingerprint").toOption)) (some (hexOf (fingerprint a.pub)))
  check "register: taken name" (contains (errOf (rs.getD 1 (failure 0 ""))) "taken")
  check "register: a key that cannot be used" (contains (errOf (rs.getD 5 (failure 0 ""))) "cannot be used")
  -- Lookup.
  let (_, r) := route now st { method := "GET", target := "/v1/users/alice" }
  checkEq "lookup alice: 200" r.status 200
  let keyBack := (r.body.getObjValAs? String "publicKey").toOption.bind fun k =>
    (readKeyBlock (Bytes.ofString k)).toOption.map fingerprint
  checkEq "lookup: the key reads back as Alice's" keyBack (some (fingerprint a.pub))
  checkEq "lookup of an unknown name: 404" (route now st { method := "GET", target := "/v1/users/zed" }).2.status 404
  -- Mailboxes.
  let boxB := hexOf (fingerprint b.pub)
  let boxA := hexOf (fingerprint a.pub)
  let m1 ← armoredMessage a b.pub 1 "one"
  let m2 ← armoredMessage a b.pub 2 "two"
  let m3 ← armoredMessage b a.pub 3 "to alice"
  let post (box msg : String) : Server.Request :=
    { method := "POST", target := s!"/v1/mailbox/{box}", body := jsonBody [("message", msg)] }
  let get (target : String) : Server.Request := { method := "GET", target }
  let (st, rs) := runAll st [post boxB m1, post boxB m2, post boxA m3,
    post boxB "hello", post (String.ofList (boxB.toList.take 10)) m1, post boxB (Armor.encode { kind := .publicKey, data := Bytes.ofList [1] }),
    post boxB.toUpper m1, post (hexOf (List.replicate 32 7)) m1]
  checkEq "post: ids, and refusals" (rs.map (·.status)) [201, 201, 201, 400, 400, 400, 201, 404]
  check "post to a key nobody registered: 404" (contains (errOf (rs.getD 7 (failure 0 ""))) "no registered user") 
  checkEq "post: increasing ids across mailboxes" (rs.take 3 |>.map fun r => (r.body.getObjValAs? Nat "id").toOption)
    [some 1, some 2, some 3]
  let ids (r : Server.Response) : List Nat :=
    match r.body.getObjValAs? (Array Lean.Json) "messages" with
    | .ok ms => ms.toList.filterMap fun m => (m.getObjValAs? Nat "id").toOption
    | .error _ => []
  let next (r : Server.Response) := (r.body.getObjValAs? Nat "next").toOption
  let r := (route now st (get s!"/v1/mailbox/{boxB}")).2
  checkEq "fetch Bob's mailbox: his messages, oldest first (upper-case hex is the same mailbox)" (ids r) [1, 2, 4]
  checkEq "fetch: next is the last id" (next r) (some 4)
  let r := (route now st (get s!"/v1/mailbox/{boxB}?after=1&limit=1")).2
  checkEq "fetch after=1 limit=1" (ids r) [2]
  checkEq "fetch after=1 limit=1: next" (next r) (some 2)
  let r := (route now st (get s!"/v1/mailbox/{boxB}?after=4")).2
  checkEq "fetch after the last: none, next unchanged" ((ids r), next r) ([], some 4)
  checkEq "fetch Alice's mailbox" (ids (route now st (get s!"/v1/mailbox/{boxA}")).2) [3]
  checkEq "fetch an empty mailbox" (ids (route now st (get s!"/v1/mailbox/{hexOf (List.replicate 32 7)}")).2) []
  for (q, what) in [("?limit=0", "limit 0"), ("?limit=100000", "limit too large"), ("?after=x", "after not a number"),
                    ("?after=1&after", "malformed query")] do
    checkEq s!"fetch with {what}: 400" (route now st (get s!"/v1/mailbox/{boxB}{q}")).2.status 400
  -- The message comes back byte for byte (armor normalized) and opens.
  match (route now st (get s!"/v1/mailbox/{boxB}?limit=1")).2.body.getObjValAs? (Array Lean.Json) "messages" with
  | .ok #[m] =>
    let text := (m.getObjValAs? String "message").toOption.getD ""
    check "a fetched message is the posted one" ((Armor.decode text).toOption.map (·.data.toList) == (Armor.decode m1).toOption.map (·.data.toList))
    check "and Bob opens it" (receive b [pin a.pub] t0 (fun _ => 0) ((Armor.decode text).toOption.map (Bytes.toList ·.data) |>.getD []) matches .ok _)
  | _ => check "fetch one" false
  -- Size limit.
  let small : State := { st with limits := { maxMessageBytes := 100 } }
  checkEq "a message over the size limit: 413" (route now small (post boxB m1)).2.status 413
  -- A full mailbox drops its oldest message.
  let capped : State := { st with limits := { maxMailbox := 3 } }
  let (capped, rs) := runAll capped [post boxB m1, post boxB m2]
  checkEq "a mailbox capped at 3: posts still accepted" (rs.map (·.status)) [201, 201]
  checkEq "a mailbox capped at 3: the newest 3 are kept" (ids (route now capped (get s!"/v1/mailbox/{boxB}")).2) [4, 5, 6]
  checkEq "other mailboxes are not affected" (ids (route now capped (get s!"/v1/mailbox/{boxA}")).2) [3]
  -- Other endpoints.
  checkEq "health" (route now {} (get "/v1/health")).2.status 200
  checkEq "unknown endpoint: 404" (route now {} (get "/v2/health")).2.status 404
  checkEq "wrong method: 405" (route now {} { method := "DELETE", target := "/v1/users/alice" }).2.status 405
  checkEq "malformed target: 400" (route now {} (get "/v1/users/a%2fb")).2.status 400
  checkEq "no leading slash: 400" (route now {} (get "v1/health")).2.status 400

/-! ## Over HTTP/1.1 (in memory) -/

open Std Std.Async Std.Http Std.Http.Internal in
/-- Send raw bytes to the handler over an in-memory connection; return what it writes back. -/
def exchange (h : Server.Handler) (raw : String) : IO String := do
  let (client, server) ← Mock.new
  let out ← Async.block do
    client.send raw.toUTF8
    client.getSendChan.close
    Std.Http.Server.serveConnection server h h.config.http |>.run
    let res ← client.recv?
    pure (res.getD .empty)
  return String.fromUTF8! out

def crlf : String := String.ofList ['\r', '\n']

def httpGet (target : String) (close : Bool := true) : String :=
  s!"GET {target} HTTP/1.1{crlf}Host: x{crlf}" ++ (if close then s!"Connection: close{crlf}" else "") ++ crlf

def httpPost (target body : String) : String :=
  s!"POST {target} HTTP/1.1{crlf}Host: x{crlf}Content-Length: {body.utf8ByteSize}{crlf}Connection: close{crlf}{crlf}{body}"

def httpSuite : Suite := .mk "server-http" do
  let h ← Server.Handler.new { log := false, maxBodyBytes := 4096 }
  let r ← exchange h (httpGet "/v1/health")
  check "GET /v1/health: 200 with JSON" (r.startsWith "HTTP/1.1 200" && contains r "application/json" &&
    contains r "\"status\":\"ok\"") r
  let a ← alice
  let r ← exchange h (httpPost "/v1/users" (jsonBody [("name", "alice"), ("publicKey", armorKey a.pub)]))
  check "POST /v1/users: 201" (r.startsWith "HTTP/1.1 201") r
  let r ← exchange h (httpGet "/v1/users/alice")
  check "the state is shared between connections: GET /v1/users/alice: 200" (r.startsWith "HTTP/1.1 200" && contains r "alice") r
  let r ← exchange h (httpPost "/v1/users" "{not json")
  check "malformed JSON: 400" (r.startsWith "HTTP/1.1 400" && contains r "not JSON") r
  let r ← exchange h (httpPost "/v1/users" (String.ofList (List.replicate 5000 'x')))
  check "a body over the limit: 413" (r.startsWith "HTTP/1.1 413") r
  let r ← exchange h (httpGet "/nowhere")
  check "unknown path: 404" (r.startsWith "HTTP/1.1 404") r
  let r ← exchange h ("DELETE /v1/health HTTP/1.1" ++ crlf ++ "Host: x" ++ crlf ++ "Connection: close" ++ crlf ++ crlf)
  check "wrong method: 405" (r.startsWith "HTTP/1.1 405") r
  -- Two requests on one connection.
  let r ← exchange h (httpGet "/v1/health" (close := false) ++ httpGet "/v1/users/alice")
  check "keep-alive: two responses on one connection" ((r.splitOn "HTTP/1.1 200").length == 3) r
  let r ← exchange h ("GARBAGE" ++ crlf ++ crlf)
  check "not HTTP: 400 from the parser" (r.startsWith "HTTP/1.1 400") r

/-! ## A real server process -/

def serverExe : System.FilePath :=
  ".lake" / "build" / "bin" / (if System.Platform.isWindows then "lean-chat-server.exe" else "lean-chat-server")

open Std Std.Async Std.Async.TCP in
/-- Send raw bytes to `127.0.0.1:port` and read until the server closes. -/
def tcpExchange (port : UInt16) (raw : String) : IO String := do
  let out ← Async.block do
    let c ← Socket.Client.mk
    c.connect (.v4 ⟨.ofParts 127 0 0 1, port⟩)
    c.send raw.toUTF8
    let mut acc := ByteArray.empty
    repeat
      match ← c.recv? 65536 with
      | some chunk => if chunk.isEmpty then break else acc := acc ++ chunk
      | none => break
    pure acc
  return String.fromUTF8! out

def processSuite : Suite := .mk "server-process" do
  check "the lean-chat-server executable exists" (← serverExe.pathExists) serverExe.toString
  let child ← IO.Process.spawn { cmd := serverExe.toString, args := #["serve", "--port", "0", "--quiet"],
                                 stdout := .piped, stderr := .null, stdin := .null }
  try
    let line ← child.stdout.getLine
    check "it announces its address" (line.startsWith "lean-chat-server listening on http://127.0.0.1:") line
    let port := (((String.ofList (line.toList.filter (!·.isWhitespace))).splitOn ":").getLast?.bind String.toNat?).getD 0
    check "on a port chosen by the OS" (port > 0) line
    let r ← tcpExchange port.toUInt16 (httpGet "/v1/health")
    check "GET /v1/health over TCP: 200" (r.startsWith "HTTP/1.1 200" && contains r "\"status\":\"ok\"") r
    let a ← alice
    let r ← tcpExchange port.toUInt16 (httpPost "/v1/users" (jsonBody [("name", "alice"), ("publicKey", armorKey a.pub)]))
    check "POST /v1/users over TCP: 201" (r.startsWith "HTTP/1.1 201") r
    let r ← tcpExchange port.toUInt16 (httpGet "/v1/users/alice")
    check "GET /v1/users/alice over TCP: 200" (r.startsWith "HTTP/1.1 200" && contains r (hexOf (fingerprint a.pub))) r
  finally
    child.kill
    discard child.wait

end LeanChat.Test.Server.Api
