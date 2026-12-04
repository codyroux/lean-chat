import Std.Http
import LeanChat.Server.Api
import LeanChat.OpenPGP.KeyGen

/-!
# `lean-chat-server serve`: the API over HTTP/1.1

`Std.Http.Server` parses requests and writes responses; for each request, `Handler` reads the body
(up to `maxBodyBytes`), runs the pure `Server.route` on the shared state under a mutex, and returns its
JSON. Every request is logged as one JSON line on standard output: time, method, path (without the
query), status, body size and duration. Bodies are never logged.

The store is in memory; persistence comes in Stage 19, TLS in Stage 20.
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

/-- The `Std.Http.Server` configuration: our body limit, short timeouts. -/
def Config.http (c : Config) : Std.Http.Config :=
  { maxBodySize := c.maxBodyBytes, generateDate := true, serverName := none }

structure Handler where
  state : Std.Mutex State
  config : Config

def statusOf (n : Nat) : Status := (Status.ofCode none n.toUInt16).getD .internalServerError

def logLine (method path : String) (status bodyBytes ms : Nat) : IO Unit := do
  let line := Lean.Json.mkObj [("time", (← OpenPGP.KeyGen.now)), ("method", method), ("path", path),
    ("status", status), ("bytes", bodyBytes), ("ms", ms)]
  let out ← IO.getStdout
  out.putStrLn line.compress
  out.flush

/-- Read the body and run the API. -/
def Handler.respond (h : Handler) (method target : String) (body : Body.Stream) :
    ContextAsync (Nat × Response) := do
  let read : ContextAsync (Except Response String) := do
    try
      let s : String ← body.readAll (maximumSize := some h.config.maxBodyBytes.toUInt64)
      pure (.ok s)
    catch e =>
      let msg := toString e
      if (msg.splitOn "exceeded maximum size").length > 1 then
        pure (.error (failure 413 s!"the request body is larger than {h.config.maxBodyBytes} bytes"))
      else pure (.error (failure 400 s!"cannot read the request body: {msg}"))
  match ← read with
  | .error r => return (0, r)
  | .ok text =>
    let now ← OpenPGP.KeyGen.now
    let r ← h.state.atomically do
      let (st', r) := route now (← get) { method, target, body := text }
      set st'
      pure r
    return (text.utf8ByteSize, r)

instance : Std.Http.Server.Handler Handler where
  ResponseBody := Body.Full
  onRequest h req := do
    let start ← IO.monoMsNow
    let method := toString req.line.method
    let target := toString req.line.uri
    let (size, r) ← h.respond method target req.body
    if h.config.log then
      logLine method ((target.splitOn "?").headD "") r.status size ((← IO.monoMsNow) - start)
    Response.new |>.status (statusOf r.status) |>.json r.body.compress
  onFailure h err := do
    if h.config.log then IO.eprintln s!"connection error: {err}"

def Handler.new (config : Config) : IO Handler := do
  return { state := ← Std.Mutex.new ({ limits := config.limits } : State), config }

/-- Start serving; returns the server (to stop it) and the address it listens on. -/
def start (config : Config) : Async (Std.Http.Server × Net.SocketAddress) := do
  let h ← Handler.new config
  let server ← Std.Http.Server.serve (.v4 ⟨config.host, config.port⟩) h config.http
  return (server, server.localAddr.getD (.v4 ⟨config.host, config.port⟩))

/-- Serve until the process is stopped. Prints `lean-chat-server listening on http://HOST:PORT`. -/
def runForever (config : Config) : IO Unit := Async.block do
  let (server, addr) ← start config
  let out ← IO.getStdout
  out.putStrLn s!"lean-chat-server listening on http://{addr}"
  out.flush
  server.waitShutdown

/-- `a.b.c.d`. -/
def parseIPv4 (s : String) : Option Net.IPv4Addr :=
  match (s.splitOn ".").mapM String.toNat? with
  | some [a, b, c, d] =>
    if a < 256 ∧ b < 256 ∧ c < 256 ∧ d < 256 then
      some (.ofParts a.toUInt8 b.toUInt8 c.toUInt8 d.toUInt8)
    else none
  | _ => none

def serveUsage : String :=
  "usage: lean-chat-server serve [--host 127.0.0.1] [--port 8080] [--max-body BYTES] [--quiet]\n" ++
  "       --port 0 picks a free port; --host 0.0.0.0 listens on every interface"

/-- `serve [--host H] [--port P] [--max-body N] [--quiet]`. -/
def serveCmd (args : List String) : IO UInt32 := do
  let rec parse (c : Config) : List String → Except String Config
    | [] => .ok c
    | "--quiet" :: rest => parse { c with log := false } rest
    | "--host" :: v :: rest => match parseIPv4 v with
      | some a => parse { c with host := a } rest
      | none => .error s!"--host: not an IPv4 address: {v}"
    | "--port" :: v :: rest => match v.toNat? with
      | some p => if p < 65536 then parse { c with port := p.toUInt16 } rest else .error "--port: at most 65535"
      | none => .error s!"--port: not a number: {v}"
    | "--max-body" :: v :: rest => match v.toNat? with
      | some n => parse { c with maxBodyBytes := n, limits := { c.limits with maxMessageBytes := n } } rest
      | none => .error s!"--max-body: not a number: {v}"
    | a :: _ => .error s!"unknown argument {a}"
  match parse {} args with
  | .error e =>
    IO.eprintln s!"lean-chat-server serve: {e}"
    IO.eprintln serveUsage
    return 2
  | .ok c =>
    try
      runForever c
      return 0
    catch e =>
      IO.eprintln s!"lean-chat-server serve: {e}"
      return 1

end LeanChat.Server
