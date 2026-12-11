import LeanChat.Server.Http
import Test.Framework
import Test.Util
import Test.Unit.KeyGen
import Test.Protocol.Attacks

/-!
The server (Stage 16).

* `server-api`: the pure `Server.route`: registration (taken names, invalid names, keys that are not
  keys or cannot be used), lookup, posting (fingerprints, messages that are not lean-chat messages, size
  limit), reading (order, `after`, `limit`, `next`, separate mailboxes), health, 404 and 405. Stage 49
  (red-team F4): ids per mailbox; reads and deletes signed by the mailbox key over a single-use,
  expiring challenge for that mailbox (an unsigned `GET`, another key's signature, another action,
  a nonce never issued, an expired, reused or other mailbox's challenge, a changed byte: refused);
  at most 8 open challenges; a full mailbox refuses posts (507) and keeps every message; a delete
  removes up to its `upto`, and ids are not reused.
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

/-- 16 bytes for a challenge's nonce. -/
def nonceOf (n : Nat) : List UInt8 := (List.range 16).map fun i => UInt8.ofNat (n + i)

/-- The URL the pure tests' server has (Stage 55): what their access statements name. -/
def testUrl : String := "http://127.0.0.1:8080"

/-- An empty server state whose URL is `testUrl`. -/
def serverState : State := { audiences := [testUrl] }

/-- An access signature by `k` for `action` on `mailbox` (default: its own) over `nonce`, in hex. -/
def accessHex (k : SecretKeyBlock) (nonce : List UInt8) (action : AccessAction)
    (mailbox : List UInt8 := fingerprint k.pub) (url : String := testUrl) : String :=
  match accessBy k now { nonce, mailbox, action, audience := audienceOf url } with
  | .ok sm => hexOf sm.serialize
  | .error _ => ""

/-- Read `box`: a challenge (nonce `nonceOf n`), then a read signed by `k`, with `fields`. -/
def signedRead (st : State) (k : SecretKeyBlock) (box : String) (fields : List (String × Lean.Json)) (n : Nat) :
    State × Response :=
  let (st, _) := route now st { method := "POST", target := s!"/v1/mailbox/{box}/challenge", fresh := nonceOf n }
  route now st { method := "POST", target := s!"/v1/mailbox/{box}/read",
                 body := jsonBody (("access", Lean.Json.str (accessHex k (nonceOf n) .read)) :: fields) }

def apiSuite : Suite := .mk "server-api" do
  let a ← alice
  let b ← bob
  let reg (name : String) (key : String) : Server.Request :=
    { method := "POST", target := "/v1/users", body := jsonBody [("name", name), ("publicKey", key)] }
  let (st, rs) := runAll serverState [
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
  -- Mailboxes (Stage 49: ids per mailbox, reads signed by the mailbox key, nothing evicted).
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
  checkEq "post: ids are per mailbox (F4b: they say nothing about other mailboxes)"
    ((rs.take 3 ++ [rs.getD 6 (failure 0 "")]).map fun r => (r.body.getObjValAs? Nat "id").toOption)
    [some 1, some 2, some 1, some 3]
  let ids (r : Server.Response) : List Nat :=
    match r.body.getObjValAs? (Array Lean.Json) "messages" with
    | .ok ms => ms.toList.filterMap fun m => (m.getObjValAs? Nat "id").toOption
    | .error _ => []
  let next (r : Server.Response) := (r.body.getObjValAs? Nat "next").toOption
  let rd (st : State) (k : SecretKeyBlock) (fields : List (String × Lean.Json)) (n : Nat) (box : String := hexOf (fingerprint k.pub)) :=
    signedRead st k box fields n
  let r := (rd st b [] 1).2
  checkEq "read Bob's mailbox, signed by his key: his messages, oldest first" (ids r) [1, 2, 3]
  checkEq "read: next is the last id" (next r) (some 3)
  let r := (rd st b [("after", 1), ("limit", 1)] 2).2
  checkEq "read after=1 limit=1" (ids r, next r) ([2], some 2)
  let r := (rd st b [("after", 3)] 3).2
  checkEq "read after the last: none, next unchanged" ((ids r), next r) ([], some 3)
  checkEq "read Alice's mailbox, signed by hers" (ids (rd st a [] 4).2) [1]
  for (f, what) in [(("limit", (0 : Lean.Json)), "limit 0"), (("limit", 100000), "limit too large"),
                    (("after", "x"), "after not a number")] do
    checkEq s!"read with {what}: 400" (rd st b [f] 5).2.status 400
  -- The message comes back byte for byte (armor normalized) and opens.
  match (rd st b [("limit", 1)] 6).2.body.getObjValAs? (Array Lean.Json) "messages" with
  | .ok #[m] =>
    let text := (m.getObjValAs? String "message").toOption.getD ""
    check "a fetched message is the posted one" ((Armor.decode text).toOption.map (·.data.toList) == (Armor.decode m1).toOption.map (·.data.toList))
    check "and Bob opens it" (receive b [pin a.pub] t0 (fun _ => 0) ((Armor.decode text).toOption.map (Bytes.toList ·.data) |>.getD []) matches .ok _)
  | _ => check "fetch one" false
  -- F4b: nobody but the mailbox key reads.
  let r := (route now st (get s!"/v1/mailbox/{boxB}")).2
  check "F4b: an unsigned GET of Bob's mailbox: 401, asking to upgrade" (r.status == 401 && contains (errOf r) "upgrade") (errOf r)
  let (stc, _) := route now st { method := "POST", target := s!"/v1/mailbox/{boxB}/challenge", fresh := nonceOf 20 }
  let readB (body : String) : Server.Request := { method := "POST", target := s!"/v1/mailbox/{boxB}/read", body }
  checkEq "a read without an access signature: 400" (route now stc (readB "{}")).2.status 400
  let r := (route now stc (readB (jsonBody [("access", accessHex a (nonceOf 20) .read (fingerprint b.pub))]))).2
  check "F4b: Bob's mailbox read with Alice's signature: 401" (r.status == 401) (errOf r)
  let r := (route now stc (readB (jsonBody [("access", accessHex b (nonceOf 20) (.delete 9))]))).2
  check "an access signature for a delete, used to read: 401" (r.status == 401 && contains (errOf r) "another action") (errOf r)
  let r := (route now stc (readB (jsonBody [("access", accessHex b (nonceOf 21) .read)]))).2
  check "a nonce the server never issued: 401" (r.status == 401 && contains (errOf r) "challenge") (errOf r)
  let r := (route (now + 301) stc (readB (jsonBody [("access", accessHex b (nonceOf 20) .read)]))).2
  check "an expired challenge: 401" (r.status == 401 && contains (errOf r) "expired") (errOf r)
  let good := accessHex b (nonceOf 20) .read
  let flipped := String.ofList (good.toList.set (good.length - 10) (if good.toList[good.length - 10]! == '0' then '1' else '0'))
  checkEq "a signature with a changed byte: 401" (route now stc (readB (jsonBody [("access", flipped)]))).2.status 401
  let (stc', r) := route now stc (readB (jsonBody [("access", good)]))
  checkEq "the right signature: 200" r.status 200
  checkEq "the same challenge again: 401 (used once)" (route now stc' (readB (jsonBody [("access", good)]))).2.status 401
  let (stA, _) := route now st { method := "POST", target := s!"/v1/mailbox/{boxA}/challenge", fresh := nonceOf 22 }
  checkEq "a challenge issued for Alice's mailbox, used for Bob's: 401"
    (route now stA (readB (jsonBody [("access", accessHex b (nonceOf 22) .read)]))).2.status 401
  checkEq "a challenge for a key nobody registered: 404"
    (route now st { method := "POST", target := s!"/v1/mailbox/{hexOf (List.replicate 32 7)}/challenge", fresh := nonceOf 23 }).2.status 404
  checkEq "a challenge without fresh randomness: 500"
    (route now st { method := "POST", target := s!"/v1/mailbox/{boxB}/challenge" }).2.status 500
  let (stMany, rs) := runAll st ((List.range 9).map fun i =>
    { method := "POST", target := s!"/v1/mailbox/{boxB}/challenge", fresh := nonceOf (30 + i) })
  checkEq "at most 8 open challenges per mailbox: the 9th is 429" (rs.map (·.status)) (List.replicate 8 201 ++ [429])
  checkEq "expired challenges do not count" (route (now + 301) stMany
    { method := "POST", target := s!"/v1/mailbox/{boxB}/challenge", fresh := nonceOf 50 }).2.status 201
  -- Access signatures are their own context (`Protocol.Access`).
  let stmt : AccessAction × Access :=
    (.read, { nonce := nonceOf 70, mailbox := fingerprint b.pub, action := .read, audience := audienceOf testUrl })
  match accessBy b now stmt.2 with
  | .ok sm =>
    check "an access signature is not a chat message (check 3)" (checkChatTag sm.sig matches .error _)
    check "nor a rotation notice" (checkRotationTag sm.sig matches .error _)
    check "it verifies under the mailbox key, saying what was signed" (verifyAccess b.pub sm == .ok stmt.2)
    check "not under another key" (verifyAccess a.pub sm matches .error _)
  | .error e => check "accessBy" false e
  match b.primary.signMessage now (Access.encode stmt.2) with
  | .ok sm =>
    check "a chat-tagged signature over an access statement is not an access signature"
      (verifyAccess b.pub sm matches .error _)
  | .error e => check "signMessage" false e
  checkEq "the access statement reads back" (Access.decode (Access.encode { stmt.2 with action := .delete 77 }))
    (.ok { stmt.2 with action := .delete 77 })
  check "a read naming an upto is refused" (Access.decode ((Access.encode stmt.2).set 60 1) matches .error _)
  checkEq "the statement is 93 bytes and ends with the server's audience"
    ((Access.encode stmt.2).length, (Access.encode stmt.2).drop 61) (93, audienceOf testUrl)
  -- Stage 55 (red-team round 2, S3): a statement names its server.
  let v1 := [0x4C, 0x43, 0x61, 0x31] ++ ((Access.encode stmt.2).take 61).drop 4
  check "a statement from before Stage 55 (LCa1, no server) is refused, asking to upgrade"
    (match Access.decode v1 with | .error e => contains e "upgrade" | .ok _ => false)
  let (stO, _) := route now st { method := "POST", target := s!"/v1/mailbox/{boxB}/challenge", fresh := nonceOf 71 }
  let readFor (url : String) (st : State) : Server.Response :=
    let body := jsonBody [("access", accessHex b (nonceOf 71) .read (url := url))]
    (route now st { method := "POST", target := s!"/v1/mailbox/{boxB}/read", body }).2
  let rOther := readFor "https://evil.example:443" stO
  check "S3: a read Bob signed for another server: 401, naming this server's URL"
    (rOther.status == 401 && contains (errOf rOther) "another server" && contains (errOf rOther) testUrl) (errOf rOther)
  checkEq "the same read, signed for this server: 200" (readFor testUrl stO).status 200
  checkEq "a server listing other URLs refuses it" (readFor testUrl { stO with audiences := ["https://other.example:443"] }).status 401
  -- The server's URLs (D39) and plain HTTP only on loopback (D41).
  let canon (s : String) : String := match Net.Url.parse s with
    | .ok u => u.canonical
    | .error e => e
  checkEq "canonical URLs: case, default port, trailing slash and query do not matter"
    [canon "HTTP://Example.org/chat/", canon "http://example.org:80/chat?x=1", canon "https://h.example"]
    ["http://example.org:80/chat", "http://example.org:80/chat", "https://h.example:443"]
  checkEq "a server on loopback accepts its address and the localhost form"
    (({} : Server.Config).audiences 8080) ["http://127.0.0.1:8080", "http://localhost:8080"]
  let pub := match Net.Url.parseServer "https://chat.example/lc/" with
    | .ok u => [u]
    | .error _ => []
  checkEq "with --public-url, exactly those" (({ publicUrls := pub } : Server.Config).audiences 8080)
    ["https://chat.example:443/lc"]
  check "plain HTTP on loopback: allowed" ((({} : Server.Config).check) matches .ok _)
  check "plain HTTP on another address: refused"
    ((({ host := .ofParts 192 0 2 1 } : Server.Config).check) matches .error _)
  check "0.0.0.0 without --public-url: refused (even with TLS, no URL to name)"
    ((({ host := .ofParts 0 0 0 0, publicUrls := [] } : Server.Config).check) matches .error _)
  checkEq "the client's URL rule"
    (["http://127.0.0.1:1", "http://localhost", "http://127.1.2.3", "https://example.org", "http://example.org",
      "http://192.168.1.5", "http://0127.0.0.1"].map fun s => (Net.Url.parseServer s) matches .ok _)
    [true, true, true, true, false, false, false]
  -- Size limit.
  let small : State := { st with limits := { maxMessageBytes := 100 } }
  checkEq "a message over the size limit: 413" (route now small (post boxB m1)).2.status 413
  -- F4a: a full mailbox refuses new posts; nothing is evicted.
  let capped : State := { st with limits := { maxMailbox := 3 } }
  let (capped, rs) := runAll capped [post boxB m1, post boxA m2]
  check "F4a: Bob's full mailbox (3): a new post is refused, 507"
    (rs.map (·.status) == [507, 201] && contains (errOf (rs.getD 0 (failure 0 ""))) "full") (errOf (rs.getD 0 (failure 0 "")))
  checkEq "F4a: Bob's messages are all still there" (ids (rd capped b [] 60).2) [1, 2, 3]
  checkEq "other mailboxes are not affected" (ids (rd capped a [] 61).2) [1, 2]
  -- Deleting what was read: only by the mailbox key, only up to `upto`; ids are not reused.
  let del (st : State) (k : SecretKeyBlock) (upto n : Nat) (box : String := boxB) : State × Server.Response :=
    let (st, _) := route now st { method := "POST", target := s!"/v1/mailbox/{box}/challenge", fresh := nonceOf n }
    route now st { method := "POST", target := s!"/v1/mailbox/{box}/delete",
                   body := jsonBody [("access", accessHex k (nonceOf n) (.delete upto) (fingerprint b.pub)), ("upto", upto)] }
  checkEq "F4a: a delete of Bob's mailbox signed by Alice: 401" (del capped a 3 62).2.status 401
  let (st2, r) := del capped b 2 63
  checkEq "Bob deletes up to 2: 200, two deleted" (r.status, (r.body.getObjValAs? Nat "deleted").toOption) (200, some 2)
  checkEq "what is left: message 3" (ids (rd st2 b [] 64).2) [3]
  let (st2, rs) := runAll st2 [post boxB m1]
  checkEq "room again: the next post is 4 (ids never reused)" (rs.map fun r => (r.body.getObjValAs? Nat "id").toOption) [some 4]
  checkEq "a delete whose signature names another upto: 401"
    (route now (route now st2 { method := "POST", target := s!"/v1/mailbox/{boxB}/challenge", fresh := nonceOf 65 }).1
      { method := "POST", target := s!"/v1/mailbox/{boxB}/delete",
        body := jsonBody [("access", accessHex b (nonceOf 65) (.delete 2)), ("upto", 4)] }).2.status 401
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
  let args := #["serve", "--port", "0", "--quiet", "--max-registrations", "1", "--max-mailbox-bytes", "100000",
                "--max-challenges", "2"]
  let child ← IO.Process.spawn { cmd := serverExe.toString, args,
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
    let b ← bob
    let r ← tcpExchange port.toUInt16 (httpPost "/v1/users" (jsonBody [("name", "bob"), ("publicKey", armorKey b.pub)]))
    check "--max-registrations 1: a second registration from this address: 429" (r.startsWith "HTTP/1.1 429") r
    let box := hexOf (fingerprint a.pub)
    let rs ← (List.range 3).mapM fun _ => tcpExchange port.toUInt16 (httpPost s!"/v1/mailbox/{box}/challenge" "")
    checkEq "--max-challenges 2: the third open challenge: 429"
      (rs.map fun r => ((r.drop 9).take 3).toString) ["201", "201", "429"]
  finally
    child.kill
    discard child.wait
  let out ← IO.Process.output { cmd := serverExe.toString, args := #["serve", "--max-challenges", "0"] }
  check "--max-challenges 0: refused, with the usage (exit 2)"
    (out.exitCode == 2 && contains out.stderr "--max-challenges: at least 1") out.stderr
  let out ← IO.Process.output { cmd := serverExe.toString, args := #["serve", "--max-mailbox-bytes", "lots"] }
  check "--max-mailbox-bytes lots: refused (exit 2)" (out.exitCode == 2 && contains out.stderr "not a number") out.stderr

end LeanChat.Test.Server.Api
