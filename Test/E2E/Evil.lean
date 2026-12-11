import LeanChat.Server.Http

/-!
# The evil server (test only)

The real server's handler with a hostile mailbox read, for the end-to-end tests: the server is part
of the attacker (`docs/PLAN.md` §5), and these are things it can do that a client posting messages
cannot. Every other request goes to the real handler. It lives under `Test/`, so it is never part of
`lean-chat-server`.

* `tamper`: change a byte in the middle of each message it serves.
* `duplicate`: serve each message twice in the same page.
* `reorder`: serve each page last message first.
* `dropFirst`: leave out the first message of each page (and move the cursor past it): it is lost.
* `ignoreCursor`: serve the mailbox from the start, whatever `after` the client sends.
* `stuck`: serve the mailbox from the start and never advance `next`.
* `unavailable`: refuse every mailbox read (503), as a server that is down would.
* `inject`: put a message in a mailbox with no check at all, not even that it is an armored message.
* `refuse text`: refuse every request (500) with `text` as its error, whatever it holds (Stage 46:
  line breaks, a fake message heading, escape sequences).

In every mode, the evil server answers a mailbox delete (Stage 49) as done and keeps the messages,
issues challenges it never checks, and serves reads without looking at the access signature: a
hostile server keeps and shows whatever it likes. Access control is tested against the real server.
-/

namespace LeanChat.Test.E2E.Evil
open LeanChat LeanChat.OpenPGP LeanChat.Server
open Std Std.Async Std.Http

inductive Mode where
  | honest
  | tamper
  | duplicate
  | reorder
  | dropFirst
  | ignoreCursor
  | stuck
  /-- Red-team round 2, S3: challenges are nonces another server issued (`EvilServer.nonces`), the
      bodies of reads and deletes are recorded (`EvilServer.captured`), and pages claim
      `next = 10^9`. -/
  | relay
  | unavailable
  | refuse (text : String)
  deriving DecidableEq, Repr

structure EvilServer where
  inner : Server.Handler
  mode : IO.Ref Mode
  /-- For `relay`: the nonces to hand out as challenges, in order. -/
  nonces : IO.Ref (List String)
  /-- For `relay`: each read or delete, as (`"read"` or `"delete"`, its body). -/
  captured : IO.Ref (List (String × String))

/-- A message with one byte changed in the middle (armor kept valid). -/
def tamperText (text : String) : String :=
  match Armor.decode text with
  | .ok blk =>
    let i := blk.data.size / 2
    Armor.encode { blk with data := blk.data.set! i (blk.data.get! i ^^^ 0x01) }
  | .error _ => text

def page (msgs : List Stored) (next : Nat) : Server.Response :=
  ok (Lean.Json.mkObj [
    ("messages", Lean.Json.arr (msgs.map fun m => Lean.Json.mkObj [("id", m.id), ("message", m.message)]).toArray),
    ("next", next)])

/-- What the evil server answers to a mailbox read (Stage 49: a signed `POST …/read`; the evil
    server does not check the signature, it serves whatever it likes). -/
def evilFetch (mode : Mode) (st : State) (box : String) (body : String) : Server.Response :=
  let after := (natField body "after" 0).getD 0
  let limit := (natField body "limit" st.limits.defaultPage).getD st.limits.defaultPage
  let all := (st.mailbox box).toList
  let honest := (all.filter (·.id > after)).take limit
  let nextOf (ms : List Stored) := (ms.getLast?.map (·.id)).getD after
  match mode with
  | .honest => page honest (nextOf honest)
  | .tamper =>
    let ms := honest.map fun m => { m with message := tamperText m.message }
    page ms (nextOf ms)
  | .duplicate => page (honest.flatMap fun m => [m, m]) (nextOf honest)
  | .reorder => page honest.reverse (nextOf honest)
  | .dropFirst => page (honest.drop 1) (nextOf honest)
  | .ignoreCursor => page (all.take limit) (nextOf (all.take limit))
  | .stuck => page (all.take limit) after
  | .relay => page honest 1000000000
  | .unavailable => failure 503 "unavailable"
  | .refuse text => failure 500 text

instance : Std.Http.Server.Handler EvilServer where
  ResponseBody := Body.Full
  onRequest e req := do
    let method := toString req.line.method
    let target := toString req.line.uri
    let r ← match ← e.mode.get with
      | .refuse text => pure (failure 500 text)
      | mode =>
        match ← e.inner.readBody req.body with
        | .error r => pure r
        | .ok text =>
          match method, splitTarget target with
          -- A hostile server need not delete: it says it did, and keeps everything (Stage 49).
          | "POST", some (["v1", "mailbox", _, "delete"], _) =>
            if mode == .relay then e.captured.modify (· ++ [("delete", text)])
            pure (ok (Lean.Json.mkObj [("deleted", 0)]))
          -- Nor check access: any nonce will do, and reads are served without a look at the signature.
          | "POST", some (["v1", "mailbox", _, "challenge"], _) =>
            let relayed ← if mode == .relay then
                e.nonces.modifyGet fun ns => (ns.head?, ns.drop 1)
              else pure none
            let nonce ← match relayed with
              | some n => pure n
              | none => pure (Protocol.Concrete.hexOf (← Crypto.Random.bytes 16).toList)
            pure (created (Lean.Json.mkObj [("nonce", nonce), ("expires", 0)]))
          | "POST", some (["v1", "mailbox", f, "read"], _) =>
            if mode == .relay then e.captured.modify (· ++ [("read", text)])
            match mailboxKey f with
            | some box =>
              let st ← e.inner.state.atomically get
              pure (evilFetch mode st box text)
            | none => pure (failure 400 "not a mailbox")
          | _, _ => e.inner.respondText method target text
    Response.new |>.status (statusOf r.status) |>.json r.body.compress
  onFailure _ _ := pure ()

/-- Put `message` in `box` as the next message, unchecked. -/
def EvilServer.inject (e : EvilServer) (box message : String) : IO Unit :=
  e.inner.state.atomically (modify fun st => st.apply (.stored box ⟨st.nextIdOf box, message⟩))

/-- The messages of `box`. -/
def EvilServer.mailbox (e : EvilServer) (box : String) : IO (List Stored) := do
  return ((← e.inner.state.atomically get).mailboxes.getD box #[]).toList

/-- Start an evil server on a free port of 127.0.0.1 (honest until told otherwise); returns it, the
    `Std.Http` server (to shut it down) and its URL. -/
def start : IO (EvilServer × Std.Http.Server × String) := do
  let inner ← Server.Handler.new { port := 0, log := false }
  let e : EvilServer := { inner, mode := ← IO.mkRef .honest, nonces := ← IO.mkRef [], captured := ← IO.mkRef [] }
  let (server, addr) ← Async.block do
    let server ← Std.Http.Server.serve (.v4 ⟨inner.config.host, 0⟩) e inner.config.http
    pure (server, server.localAddr)
  let port := match addr with
    | some (.v4 a) => a.port
    | some (.v6 a) => a.port
    | none => 0
  return (e, server, s!"http://127.0.0.1:{port}")

end LeanChat.Test.E2E.Evil
