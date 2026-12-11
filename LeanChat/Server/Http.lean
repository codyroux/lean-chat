import Std.Http
import LeanChat.Server.Api
import LeanChat.Server.Store
import LeanChat.OpenPGP.KeyGen
import LeanChat.Crypto.Random
import LeanChat.Net.Url
import LeanChat.Net.Tls

/-!
# `lean-chat-server serve`: the API over HTTP/1.1

`Std.Http.Server` parses requests and writes responses; for each request, `Handler` reads the body
(up to `maxBodyBytes`), runs the pure `Server.handle` on the shared state, and returns its JSON.
Every request is logged as one JSON line on standard output: time, method, path (without the
query), status, body size and duration. Bodies are never logged.

**The lock** (Stage 50, red-team F4c). `handle` runs in two parts (`Server.prepare`,
`Server.commit`; `commit_prepare` proves them `handle`): reading the body (JSON, armor, packet
parsing, a new key's checks) without the state, then the rest under the mutex. So a large or slow
request holds the lock only for looking up the state, a stored key's signature check (Ed25519, in
C) and the change. A request answered without the state (health, a bad target) never takes it. The
client's address (`Request.client`: the IPv4 address, or the /64 prefix of an IPv6 one) counts
registrations (`Limits.maxRegistrations`); behind a proxy, every client has the proxy's address.

With `--data DIR` (Stage 19), each change is appended to the log (`Server.Store`) before it is applied
and answered, still under the mutex, so the log's order is the order of the changes. If the log
cannot be written, the change is not made and the answer is `500`. Without `--data` the state is
only in memory. Challenges and reads (Stage 49) change only what a restart may forget, and are not
written. Each request gets 16 random bytes from `Crypto.Random`, the nonce of a challenge.

With `--tls-cert FILE --tls-key FILE` (Stage 20), the server speaks HTTPS only: each connection is
wrapped in TLS (`Net.Tls.serve`, BearSSL's engine) and the same handler runs over it. The files are
read and checked at startup (an EC key that belongs to the certificate). Without them, the server
listens only on loopback (Stage 55, D41, `Config.check`): over plain HTTP, anyone on the path could
relay a user's access signatures. Behind a TLS proxy, it listens on 127.0.0.1 with `--public-url`.

**The server's URLs** (Stage 55, D39). A mailbox access statement names the server the client
meant (`Protocol.Access`). The server accepts its `--public-url`s, or by default its listen
address, with the `localhost` form on loopback (`Config.audiences`). They are set in the state once
the port is bound, and printed at startup.
-/

namespace LeanChat.Server

open Std Std.Async Std.Http

structure Config where
  host : Net.IPv4Addr := .ofParts 127 0 0 1
  /-- `0`: a port chosen by the OS (printed on startup). -/
  port : UInt16 := 8080
  /-- Largest request body. -/
  maxBodyBytes : Nat := 2 * 1024 * 1024
  limits : Limits := {}
  /-- Log each request on standard output. -/
  log : Bool := true
  /-- Keep the state in this directory (`log.jsonl`); `none`: in memory only. -/
  dataDir : Option System.FilePath := none
  /-- Serve HTTPS with these credentials; `none`: plain HTTP, only on loopback (Stage 55, D41). -/
  tls : Option Net.Tls.ServerCredentials := none
  /-- The URLs clients use for this server (`--public-url`, Stage 55, D39): an access statement
      must name one of them. Empty: the listen address (`Config.audiences`). -/
  publicUrls : List Net.Url := []

def Config.scheme (c : Config) : String := if c.tls.isSome then "https" else "http"

/-- **The server's own URLs**, canonical (`Net.Url.canonical`), with the port it listens on: the
    `--public-url`s, or else its listen address, with the `localhost` form too on loopback. What
    an access statement must name (`State.audiences`, D39). -/
def Config.audiences (c : Config) (port : UInt16) : List String :=
  if !c.publicUrls.isEmpty then c.publicUrls.map Net.Url.canonical
  else
    let at_ (host : String) : String :=
      Net.Url.canonical { https := c.tls.isSome, host, port, target := "/" }
    let host := toString c.host
    if Net.isLoopbackHost host then [at_ host, at_ "localhost"] else [at_ host]

/-- **Plain HTTP only on loopback** (Stage 55, D41), and an address clients can name. -/
def Config.check (c : Config) : Except String Unit := do
  let host := toString c.host
  if c.tls.isNone && !Net.isLoopbackHost host then
    throw s!"plain HTTP is served only on loopback (127.x.x.x), not on {host}: give --tls-cert and --tls-key, or listen on 127.0.0.1 behind a TLS proxy (with --public-url https://…)"
  if host == "0.0.0.0" && c.publicUrls.isEmpty then
    throw "--host 0.0.0.0: give --public-url, the URL clients use for this server (access signatures name it)"

/-- The `Std.Http.Server` configuration: our body limit, short timeouts. -/
def Config.http (c : Config) : Std.Http.Config :=
  { maxBodySize := c.maxBodyBytes, generateDate := true, serverName := none }

structure Handler where
  state : Std.Mutex State
  config : Config
  /-- The log changes are written to (with `dataDir`). -/
  store : Option Log := none
  /-- What loading the data directory found, for the startup message. -/
  loadNote : String := ""
  /-- For tests: run after a request is prepared, before the lock is taken. -/
  onPrepared : Option (Prepared → IO Unit) := none

def statusOf (n : Nat) : Status := (Status.ofCode none n.toUInt16).getD .internalServerError

def logLine (method path : String) (status bodyBytes ms : Nat) : IO Unit := do
  let line := Lean.Json.mkObj [("time", (← OpenPGP.KeyGen.now)), ("method", method), ("path", path),
    ("status", status), ("bytes", bodyBytes), ("ms", ms)]
  let out ← IO.getStdout
  out.putStrLn line.compress
  out.flush

/-- Read a request body, up to the limit. -/
def Handler.readBody (h : Handler) (body : Body.Stream) : ContextAsync (Except Response String) := do
  try
    let s : String ← body.readAll (maximumSize := some h.config.maxBodyBytes.toUInt64)
    pure (.ok s)
  catch e =>
    let msg := toString e
    if (msg.splitOn "exceeded maximum size").length > 1 then
      pure (.error (failure 413 s!"the request body is larger than {h.config.maxBodyBytes} bytes"))
    else pure (.error (failure 400 s!"cannot read the request body: {msg}"))

/-- Run the API on a request whose body has been read, from the address `client`: prepared
    without the lock, then committed under it, the change written to the log (if durable) before it
    is applied. Each request gets 16 fresh random bytes, for a challenge. -/
def Handler.respondText (h : Handler) (method target text : String) (client : String := "") :
    IO Response := do
    let now ← OpenPGP.KeyGen.now
    let fresh := (← Crypto.Random.bytes 16).toList
    let p := prepare now h.config.limits { method, target, body := text, fresh, client }
    if let some hook := h.onPrepared then hook p
    -- An answer that needs no state does not take the lock.
    if let .answer r := p then return r
    h.state.atomically do
      let st ← get
      match commit now st p with
      | (none, r) => pure r
      | (some e, r) =>
        let saved ← match h.store with
          | some l => if e.durable then (l.append e).toBaseIO else pure (.ok ())
          | none => pure (.ok ())
        match saved with
        | .ok () =>
          set (st.apply e)
          pure r
        | .error err =>
          IO.eprintln s!"cannot write the log: {err}"
          pure (failure 500 "the server cannot save the change; nothing was changed")

/-- Read the body and run the API. -/
def Handler.respond (h : Handler) (method target client : String) (body : Body.Stream) :
    ContextAsync (Nat × Response) := do
  match ← h.readBody body with
  | .error r => return (0, r)
  | .ok text => return (text.utf8ByteSize, ← h.respondText method target text client)

/-- What the registration limit counts a client by: its IPv4 address, or its IPv6 address's /64
    prefix (one site's many addresses). -/
def clientKey : Net.SocketAddress → String
  | .v4 a => toString a.addr
  | .v6 a => ":".intercalate ((a.addr.segments.toList.take 4).map fun s => String.ofList (Nat.toDigits 16 s.toNat)) ++ "::/64"

instance : Std.Http.Server.Handler Handler where
  ResponseBody := Body.Full
  onRequest h req := do
    let start ← IO.monoMsNow
    let method := toString req.line.method
    let target := toString req.line.uri
    let client := match req.extensions.get Std.Http.Server.RemoteAddr with
      | some a => clientKey a.addr
      | none => ""
    let (size, r) ← h.respond method target client req.body
    if h.config.log then
      logLine method ((target.splitOn "?").headD "") r.status size ((← IO.monoMsNow) - start)
    Response.new |>.status (statusOf r.status) |>.json r.body.compress
  onFailure h err := do
    if h.config.log then IO.eprintln s!"connection error: {err}"

/-- A handler for `config`: with `dataDir`, its state is loaded from the log there. -/
def Handler.new (config : Config) : IO Handler := do
  match config.dataDir with
  | none => return { state := ← Std.Mutex.new ({ limits := config.limits } : State), config }
  | some dir =>
    let l ← loadData dir config.limits
    let note := s!"data in {dir}: {l.state.users.size} user(s), {l.state.messageCount} message(s)" ++
      (if l.tornDropped then " (an incomplete last line of the log was dropped)" else "")
    return { state := ← Std.Mutex.new l.state, config, store := some l.log, loadNote := note }

/-- Serve with `h`; returns the server (to stop it) and the address it listens on. -/
def Handler.serve (h : Handler) : Async (Std.Http.Server × Net.SocketAddress) := do
  let config := h.config
  if let .error e := config.check then throw (IO.userError e)
  let addr : Net.SocketAddress := .v4 ⟨config.host, config.port⟩
  let server ← match config.tls with
    | some creds => Net.Tls.serve addr h creds config.http
    | none => Std.Http.Server.serve addr h config.http
  let bound := server.localAddr.getD (.v4 ⟨config.host, config.port⟩)
  let port := match bound with
    | .v4 a => a.port
    | .v6 a => a.port
  h.state.atomically (modify fun st => { st with audiences := config.audiences port })
  return (server, bound)

/-- Start serving; returns the server (to stop it) and the address it listens on. -/
def start (config : Config) : Async (Std.Http.Server × Net.SocketAddress) := do
  (← Handler.new config).serve

/-- Serve until the process is stopped. Prints `lean-chat-server listening on http://HOST:PORT`
    (`https://` with TLS) first, then (unless `--quiet`) where the state is kept. -/
def runForever (config : Config) : IO Unit := do
  let h ← Handler.new config
  Async.block do
    let (server, addr) ← h.serve
    let out ← IO.getStdout
    out.putStrLn s!"lean-chat-server listening on {config.scheme}://{addr}"
    if let some creds := config.tls then
      out.putStrLn s!"TLS key pin (clients use: --server-pin '{creds.pin}')"
    let port := match addr with
      | .v4 a => a.port
      | .v6 a => a.port
    out.putStrLn s!"mailbox access accepted for: {", ".intercalate (config.audiences port)}"
    if config.log then
      out.putStrLn (if h.loadNote.isEmpty then "no --data: the state is kept in memory only" else h.loadNote)
    out.flush
    server.waitShutdown

def serveUsage : String :=
  "usage: lean-chat-server serve [--data DIR] [--host 127.0.0.1] [--port 8080] [--max-body BYTES]\n" ++
  "                              [--max-mailbox N] [--max-mailbox-bytes BYTES] [--max-registrations N]\n" ++
  "                              [--max-challenges N] [--tls-cert FILE --tls-key FILE]\n" ++
  "                              [--public-url URL]... [--quiet]\n" ++
  "       --data keeps users and mailboxes in DIR/log.jsonl (without it, in memory only)\n" ++
  "       --max-mailbox: messages a mailbox holds; a full one refuses new posts (default 10000)\n" ++
  "       --max-mailbox-bytes: bytes a mailbox holds, the same way (default 67108864, 64 MiB)\n" ++
  "       --max-registrations: registrations from one address per hour (default 10)\n" ++
  "       --max-challenges: open read challenges per mailbox (default 8)\n" ++
  "       --tls-cert, --tls-key: serve HTTPS (PEM certificate chain, unencrypted EC key;\n" ++
  "         scripts/gen-dev-cert.sh makes a self-signed pair); without them, only a loopback --host\n" ++
  "       --public-url: a URL clients use for this server (repeatable; default: the listen address).\n" ++
  "         Mailbox access signatures name it; behind a TLS proxy, give the proxy's https:// URL\n" ++
  "       --port 0 picks a free port; --host 0.0.0.0 listens on every interface (needs --public-url)"

/-- The `--tls-cert` and `--tls-key` values, and the other arguments. -/
def takeTlsArgs : List String → Option String × Option String × List String
  | "--tls-cert" :: v :: rest => let (_, k, r) := takeTlsArgs rest; (some v, k, r)
  | "--tls-key" :: v :: rest => let (c, _, r) := takeTlsArgs rest; (c, some v, r)
  | a :: rest => let (c, k, r) := takeTlsArgs rest; (c, k, a :: r)
  | [] => (none, none, [])

/-- `serve [--data DIR] [--host H] [--port P] [--max-body N] [--max-mailbox N]
    [--max-mailbox-bytes N] [--max-registrations N] [--max-challenges N]
    [--tls-cert FILE --tls-key FILE] [--public-url URL]... [--quiet]`. -/
def serveCmd (args : List String) : IO UInt32 := do
  let rec parse (c : Config) : List String → Except String Config
    | [] => .ok c
    | "--quiet" :: rest => parse { c with log := false } rest
    | "--host" :: v :: rest => match LeanChat.Net.parseIPv4 v with
      | some a => parse { c with host := a } rest
      | none => .error s!"--host: not an IPv4 address: {v}"
    | "--port" :: v :: rest => match v.toNat? with
      | some p => if p < 65536 then parse { c with port := p.toUInt16 } rest else .error "--port: at most 65535"
      | none => .error s!"--port: not a number: {v}"
    | "--data" :: v :: rest => parse { c with dataDir := some v } rest
    | "--public-url" :: v :: rest => match LeanChat.Net.Url.parseServer v with
      | .ok u => parse { c with publicUrls := c.publicUrls ++ [u] } rest
      | .error e => .error s!"--public-url: {e}"
    | "--max-mailbox" :: v :: rest => match v.toNat? with
      | some n => if n > 0 then parse { c with limits := { c.limits with maxMailbox := n } } rest
                  else .error "--max-mailbox: at least 1"
      | none => .error s!"--max-mailbox: not a number: {v}"
    | "--max-mailbox-bytes" :: v :: rest => match v.toNat? with
      | some n => if n > 0 then parse { c with limits := { c.limits with maxMailboxBytes := n } } rest
                  else .error "--max-mailbox-bytes: at least 1"
      | none => .error s!"--max-mailbox-bytes: not a number: {v}"
    | "--max-registrations" :: v :: rest => match v.toNat? with
      | some n => parse { c with limits := { c.limits with maxRegistrations := n } } rest
      | none => .error s!"--max-registrations: not a number: {v}"
    | "--max-challenges" :: v :: rest => match v.toNat? with
      | some n => if n > 0 then parse { c with limits := { c.limits with maxChallenges := n } } rest
                  else .error "--max-challenges: at least 1"
      | none => .error s!"--max-challenges: not a number: {v}"
    | "--max-body" :: v :: rest => match v.toNat? with
      | some n => parse { c with maxBodyBytes := n, limits := { c.limits with maxMessageBytes := n } } rest
      | none => .error s!"--max-body: not a number: {v}"
    | a :: _ => .error s!"unknown argument {a}"
  let (cert, key, rest) := takeTlsArgs args
  let parsed : Except String Config := match cert, key with
    | some _, none | none, some _ => .error "--tls-cert and --tls-key go together"
    | _, _ => parse {} rest
  match parsed with
  | .error e =>
    IO.eprintln s!"lean-chat-server serve: {e}"
    IO.eprintln serveUsage
    return 2
  | .ok c =>
    try
      let c ← match cert, key with
        | some cert, some key => pure { c with tls := some (← Net.Tls.ServerCredentials.load cert key) }
        | _, _ => pure c
      runForever c
      return 0
    catch e =>
      IO.eprintln s!"lean-chat-server serve: {e}"
      return 1

def rebindUsage : String :=
  "usage: lean-chat-server rebind NAME KEYFILE --data DIR\n" ++
  "       binds NAME to the key in KEYFILE (armored), whatever key it held: for a name whose key was\n" ++
  "       revoked (a revoked key names no successor, and the name stays taken) or lost.\n" ++
  "       Check the key's fingerprint with its owner out of band first: once a key is revoked, the\n" ++
  "       server cannot tell its owner from whoever revoked it. Stop the server first: the change is\n" ++
  "       written to DIR/log.jsonl, and served from the next start."

/-- `rebind NAME KEYFILE --data DIR` (Stage 51, D32): the operator's way to give a name a new key,
    `Server.rebind`, written to the log. -/
def rebindCmd (args : List String) : IO UInt32 := do
  let rec parse (dir : Option String) (pos : List String) :
      List String → Except String (Option String × List String)
    | [] => .ok (dir, pos.reverse)
    | "--data" :: v :: rest => parse (some v) pos rest
    | a :: rest => if a.startsWith "-" then .error s!"unknown argument {a}" else parse dir (a :: pos) rest
  let fail (e : String) (code : UInt32) : IO UInt32 := do
    IO.eprintln s!"lean-chat-server rebind: {e}"
    if code == 2 then IO.eprintln rebindUsage
    return code
  match parse none [] args with
  | .error e => fail e 2
  | .ok (none, _) => fail "--data DIR is required: the data directory of the server" 2
  | .ok (some dir, [name, file]) =>
    try
      unless ← (logPath dir).pathExists do return ← fail s!"no log in {dir}" 1
      let keyText ← IO.FS.readFile file
      let l ← loadData dir {}
      let old := (l.state.users.get? name).map (Protocol.Concrete.hexOf ·.fingerprint)
      match rebind (← OpenPGP.KeyGen.now) l.state name keyText with
      | .error e => fail e 1
      | .ok e =>
        l.log.append e
        let fpr := match e with
          | .rebound u => Protocol.Concrete.hexOf u.fingerprint
          | _ => "?"
        IO.println s!"'{name}' is bound to the key {fpr} (it held {old.getD "?"}); the server serves it from its next start"
        IO.println s!"contacts must pin it again, after checking its fingerprint with the owner: lean-chat contact fetch {name} --fingerprint '…'"
        return 0
    catch e => fail (toString e) 1
  | .ok _ => fail "give a name and a key file" 2

end LeanChat.Server
