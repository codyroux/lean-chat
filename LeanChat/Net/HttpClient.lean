import Std.Http
import Std.Async
import Lean.Data.Json
import LeanChat.Net.Url
import LeanChat.Net.Tls
import LeanChat.Version

/-!
# A small HTTP/1.1 client

One request per connection (`Connection: close`), over `Std.Async.TCP`. The HTTP/1.1 work is done by
the same state machine that runs `Std.Http.Server` (`Std.Http.Protocol.H1.Machine`), used in its client
direction (`Direction.sending`): it writes the request and parses the response (`Content-Length`,
chunked, or read to end of stream). That machine is pure, so the exchange is too: `Exchange.start`
gives the bytes to send, `Exchange.feed` takes the bytes received, and only `request` touches the
network. Proved: whatever the server sends, the body kept in memory never exceeds the limit
(`Exchange.feed_bounded`).

Every step has a time limit: looking up the host, connecting, and the exchange itself
(`Config.timeoutMs`). Host names are resolved with the OS resolver; each address is tried in turn.

`https://` (Stage 21) runs the same exchange over a TLS connection (`Net.Tls`), which checks the server
by `Config.tls`: a pin of its key, or CA certificates. There is no default: an `https://` request
without either is refused, since lean-chat uses no system certificate store. TLS is defence in depth:
the server is untrusted either way, so nothing here is relied on for security; responses are only
data for the protocol to check.
-/

namespace LeanChat.Net

open Std Std.Async Std.Http Std.Http.Protocol.H1

structure Config where
  /-- Time allowed to look up the host and to connect to it, each. -/
  connectTimeoutMs : Nat := 10000
  /-- Time allowed for the exchange, from sending the request to the last byte of the response. -/
  timeoutMs : Nat := 30000
  /-- Largest response body accepted. -/
  maxResponseBytes : Nat := 16 * 1024 * 1024
  userAgent : String := s!"lean-chat/{LeanChat.version}"
  /-- How to check an `https://` server. -/
  tls : Option Tls.Trust := none

structure Request where
  method : String := "GET"
  url : Url
  /-- Extra headers. `Host`, `Connection` and the body's framing are set by the client. -/
  headers : List (String × String) := []
  body : ByteArray := .empty

structure Response where
  status : Nat
  /-- Header names in lower case, in the order received. -/
  headers : List (String × String)
  body : ByteArray

def Response.header? (r : Response) (name : String) : Option String :=
  r.headers.lookup name.toLower

def Response.text (r : Response) : Except String String :=
  match String.fromUTF8? r.body with
  | some s => .ok s
  | none => .error "the response body is not UTF-8 text"

def Response.json (r : Response) : Except String Lean.Json := do
  (Lean.Json.parse (← r.text)).mapError fun e => s!"the response body is not JSON: {e}"

/-! ## The exchange, as a pure state machine -/

/-- Headers the client sets itself. -/
def reservedHeaders : List String := ["host", "connection", "content-length", "transfer-encoding"]

/-- The head of the request: method, target, `Host`, `Connection: close`, `Content-Length`. -/
def requestHead (req : Request) : Except String Request.Head := do
  let some method := Method.ofString? req.method | throw s!"not an HTTP method: {req.method}"
  let some uri := RequestTarget.parse? req.url.target | throw s!"not a valid request target: {req.url.target}"
  let some host := Header.Value.ofString? req.url.authority | throw s!"invalid host: {req.url.authority}"
  let mut hs := Headers.empty |>.insert .host host |>.insert .connection (.mk "close")
  if !req.body.isEmpty || method == .post || method == .put then
    hs := hs.insert .contentLength (.ofString! (toString req.body.size))
  for (k, v) in req.headers do
    if reservedHeaders.contains k.toLower then throw s!"the {k} header is set by the client"
    let some hs' := hs.insert? k v | throw s!"invalid header: {k}: {v}"
    hs := hs'
  return { method, version := .v11, uri, headers := hs }

/-- An exchange in progress: the machine, and the response read so far. -/
structure Exchange where
  machine : Machine .sending
  /-- The response head, once read. -/
  head : Option Response.Head := none
  body : ByteArray := .empty
  /-- Largest body accepted. -/
  limit : Nat
  done : Bool := false
  error : Option String := none

/-- The body is within the limit. -/
def Exchange.Bounded (x : Exchange) : Prop := x.body.size ≤ x.limit

/-- Start an exchange: the machine with the request written, and the bytes to send. -/
def Exchange.start (cfg : Config) (req : Request) : Except String (Exchange × ByteArray) := do
  let head ← requestHead req
  let m : Machine .sending :=
    { config := { agentName := Header.Value.ofString? cfg.userAgent, maxBodySize := cfg.maxResponseBytes,
                  enableKeepAlive := false } }
  let m := m.send head
  let m := if req.body.isEmpty then m else m.sendData #[Chunk.ofByteArray req.body]
  let m := m.userClosedBody
  -- The machine writes the whole request in a step or two; a few more are harmless.
  let (m, out) := (List.range 4).foldl (fun (m, out) _ =>
    let (m, r) := m.step
    (m, out ++ r.output.toByteArray)) (m, ByteArray.empty)
  if m.failed then throw "the request could not be encoded"
  return ({ machine := m, limit := cfg.maxResponseBytes }, out)

def Exchange.fail (x : Exchange) (msg : String) : Exchange :=
  { x with error := some msg }

/-- Take an event from the machine. Interim (1xx) heads are skipped. -/
def Exchange.onEvent (x : Exchange) : Event .sending → Exchange
  | .endHeaders h => if h.status.isInformational then x else { x with head := some h }
  | .failed .entityTooLarge => x.fail s!"the response body is larger than {x.limit} bytes"
  | .failed e => x.fail s!"malformed response from the server ({repr e})"
  | _ => x

/-- The response has ended without a final body chunk: a body that is empty by length or by status. -/
def ended (m : Machine .sending) (events : Array (Event .sending)) : Bool :=
  m.isReaderComplete || m.isReaderClosed || events.any (· matches .closeBody)

/-- Add a piece of the body, refusing to go over the limit. -/
def Exchange.addChunk (x : Exchange) (c : PulledChunk) : Exchange :=
  if x.body.size + c.chunk.data.size > x.limit then
    x.fail s!"the response body is larger than {x.limit} bytes"
  else
    { x with body := x.body ++ c.chunk.data, done := c.final }

/-- Run the machine until it makes no more progress. -/
def Exchange.drive : Nat → Exchange → Exchange
  | 0, x => x
  | fuel + 1, x =>
    if x.done || x.error.isSome then x
    else
      let (m, r) := x.machine.step
      let x := r.events.foldl Exchange.onEvent { x with machine := m }
      if x.error.isSome then x
      else
        let (m, c) := x.machine.pullBody
        let x := { x with machine := m }
        match c with
        | some c => Exchange.drive fuel (x.addChunk c)
        | none =>
          if x.head.isSome && ended x.machine r.events then { x with done := true }
          else if r.events.any (fun e => !(e matches .needMoreData _)) then Exchange.drive fuel x
          else x

/-- Take bytes received from the server; `eof` when the server has closed the connection. -/
def Exchange.feed (x : Exchange) (data : ByteArray) (eof : Bool) : Exchange :=
  let m := x.machine.feed data
  let m := if eof then m.noMoreInput else m
  let x := Exchange.drive (2 * data.size + 64) { x with machine := m }
  if eof && !x.done && x.error.isNone then
    x.fail "the server closed the connection before the response was complete"
  else x

/-- The response, once the exchange is done. -/
def Exchange.response? (x : Exchange) : Option Response := do
  guard x.done
  let h ← x.head
  return { status := h.status.toCode.toNat,
           headers := h.headers.toList.map fun (k, v) => ((toString k).toLower, toString v),
           body := x.body }

/-! ### The body stays within the limit -/

theorem Exchange.onEvent_body (x : Exchange) (e : Event .sending) :
    (x.onEvent e).body = x.body ∧ (x.onEvent e).limit = x.limit := by
  unfold onEvent fail
  split <;> (try split) <;> exact ⟨rfl, rfl⟩

theorem Exchange.foldl_onEvent_body (es : List (Event .sending)) (x : Exchange) :
    (es.foldl Exchange.onEvent x).body = x.body ∧ (es.foldl Exchange.onEvent x).limit = x.limit := by
  induction es generalizing x with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (x.onEvent e)
    obtain ⟨h3, h4⟩ := x.onEvent_body e
    exact ⟨h1.trans h3, h2.trans h4⟩

theorem Exchange.addChunk_bounded (x : Exchange) (c : PulledChunk) (h : x.Bounded) :
    (x.addChunk c).Bounded := by
  unfold addChunk fail Bounded
  split
  · exact h
  · simp only [ByteArray.size_append]; omega

theorem Exchange.drive_bounded (fuel : Nat) (x : Exchange) (h : x.Bounded) : (x.drive fuel).Bounded := by
  induction fuel generalizing x with
  | zero => exact h
  | succ fuel ih =>
    unfold drive
    split
    · exact h
    · have hev := Exchange.foldl_onEvent_body (x.machine.step.2.events.toList)
        { x with machine := x.machine.step.1 }
      simp only [← Array.foldl_toList] at *
      have hb : (List.foldl Exchange.onEvent { x with machine := x.machine.step.1 }
          x.machine.step.2.events.toList).Bounded := by
        unfold Bounded; rw [hev.1, hev.2]; exact h
      split
      · exact hb
      · split
        · exact ih _ (addChunk_bounded _ _ hb)
        · split
          · exact hb
          · split
            · exact ih _ hb
            · exact hb

/-- Whatever the server sends, the body kept in memory is within the limit. -/
theorem Exchange.feed_bounded (x : Exchange) (data : ByteArray) (eof : Bool) (h : x.Bounded) :
    (x.feed data eof).Bounded := by
  have key : ∀ m : Machine .sending, (drive (2 * data.size + 64) { x with machine := m }).Bounded :=
    fun m => drive_bounded _ _ h
  unfold feed
  dsimp only
  split <;> split <;> exact key _

/-! ## Over the network -/

/-- Run `act`, failing if it takes longer than `ms`. On a timeout `act` is not cancelled: it is left
    to finish on its own, which a lookup or a connection attempt does (the OS gives up on it). Reads
    use `recvWithin`, which is cancelled. -/
def withTimeout {α : Type} (ms : Nat) (what : String) (act : Async α) : Async α := do
  let r ← Async.race (some <$> act) (do Async.sleep (Std.Time.Millisecond.Offset.ofNat ms); pure none)
  match r with
  | some a => pure a
  | none => throw (IO.userError s!"{what}: no answer within {ms} ms")

/-- `recvWithin` for any source of received bytes. -/
def recvWithinFrom (sel : Selector (Option ByteArray)) (ms : Nat) : Async (Option (Option ByteArray)) := do
  Selectable.one #[
    .case sel (fun d => pure (some d)),
    .case (← Selector.sleep (Std.Time.Millisecond.Offset.ofNat ms)) (fun _ => pure none)]

/-- Read from `sock`, waiting at most `ms`: `none` if the time is up, and then the read is cancelled.
    (A read left pending on a server that never answers would never finish, and would keep the
    socket, and the process, alive.) -/
def recvWithin (sock : TCP.Socket.Client) (ms : Nat) : Async (Option (Option ByteArray)) :=
  recvWithinFrom (sock.recvSelector 65536) ms

/-- The addresses of `host`: an IPv4 literal as is, a name through the OS resolver. -/
def resolve (cfg : Config) (host : String) (port : UInt16) : Async (Array Std.Net.SocketAddress) := do
  if let some a := parseIPv4 host then return #[.v4 ⟨a, port⟩]
  let ips ← try withTimeout cfg.connectTimeoutMs s!"looking up {host}" (DNS.getAddrInfo host (toString port))
    catch e => throw (IO.userError s!"cannot find the address of {host}: {e}")
  if ips.isEmpty then throw (IO.userError s!"cannot find the address of {host}")
  return ips.map fun
    | .v4 a => .v4 ⟨a, port⟩
    | .v6 a => .v6 ⟨a, port⟩

/-- Connect to the first address that accepts. -/
def connectAny (cfg : Config) (url : Url) (addrs : Array Std.Net.SocketAddress) :
    Async TCP.Socket.Client := do
  let mut lastError := s!"cannot connect to {url.authority}"
  for a in addrs do
    try
      let s ← TCP.Socket.Client.mk
      withTimeout cfg.connectTimeoutMs s!"connecting to {a}" (s.connect a)
      return s
    catch e =>
      let shown := if toString a == url.authority then url.authority else s!"{url.authority} ({a})"
      lastError := s!"cannot connect to {shown}: {e}"
  throw (IO.userError lastError)

/-- Read the response from `sel` (the received bytes; `none` or empty: the end of the stream) until
    the exchange is complete, by `deadline`. `atEnd` explains an end of stream, if it was a failure. -/
def readResponse (cfg : Config) (url : Url) (x : Exchange) (sel : Selector (Option ByteArray))
    (deadline : Nat) (atEnd : Async (Option String)) : Async Response := do
  let mut x := x
  repeat
    let ms := deadline - (← IO.monoMsNow)
    if ms = 0 then throw (IO.userError s!"{url}: no complete answer within {cfg.timeoutMs} ms")
    let eof ← match ← recvWithinFrom sel ms with
      | none => throw (IO.userError s!"{url}: no answer within {cfg.timeoutMs} ms")
      | some (some data) =>
        if data.isEmpty then pure true else
          x := x.feed data false
          pure false
      | some none => pure true
    if eof then
      if let some why := ← atEnd then throw (IO.userError s!"{url}: {why}")
      x := x.feed .empty true
    if let some e := x.error then throw (IO.userError s!"{url}: {e}")
    if let some r := x.response? then return r
  throw (IO.userError s!"{url}: no response")

/-- Send a request and read the whole response. Statuses other than 2xx are not errors here. -/
def request (cfg : Config) (req : Request) : IO Response := do
  let trust ← if req.url.https then
      match cfg.tls with
      | some t => pure (some t)
      | none => throw (IO.userError s!"{req.url}: an https:// server needs its key's pin (--server-pin) or CA certificates (--server-ca)")
    else if !req.url.plainAllowed then throw (IO.userError req.url.plainRefusal)
    else pure none
  let (x, bytes) ← match Exchange.start cfg req with
    | .ok r => pure r
    | .error e => throw (IO.userError e)
  Async.block do
    let addrs ← resolve cfg req.url.host req.url.port
    let sock ← connectAny cfg req.url addrs
    let deadline := (← IO.monoMsNow) + cfg.timeoutMs
    match trust with
    | none =>
      sock.send bytes
      readResponse cfg req.url x (sock.recvSelector 65536) deadline (pure none)
    | some t =>
      let conn ← Tls.connectOver sock req.url.host t
      try
        conn.send bytes
        -- At the end of the stream, the pump has stopped: if TLS failed, say why.
        readResponse cfg req.url x conn.incoming.recvSelector deadline (do
          return (← conn.wait).failure.map (s!"TLS: {·}"))
      finally
        conn.close
        discard conn.wait

/-! ## JSON -/

/-- `GET` or `POST` (with a JSON body) and parse the response as JSON. -/
def requestJson (cfg : Config) (method : String) (url : Url) (body : Option Lean.Json := none) :
    IO (Nat × Lean.Json) := do
  let req : Request := match body with
    | some j => { method, url, headers := [("Content-Type", "application/json")], body := j.compress.toUTF8 }
    | none => { method, url, headers := [("Accept", "application/json")] }
  let r ← request cfg req
  match r.json with
  | .ok j => return (r.status, j)
  | .error e => throw (IO.userError s!"{url}: HTTP {r.status}: {e}")

end LeanChat.Net
