import LeanChat.Server.Http
import Test.Framework
import Test.Util
import Test.Server.Api

/-!
Server resources (Stage 50, red-team F4c).

`server-resources`:
* **Bytes per mailbox** (pure `route`): posts fit until the mailbox's bytes would go over
  `maxMailboxBytes`, then `507`, saying so; other mailboxes are not affected; a message larger than
  the whole budget is refused even by an empty mailbox; a delete makes room again.
* **Registrations per address** (pure `route`): at most `maxRegistrations` from one address in
  `registrationWindow` seconds (`429`, saying so); another address is not affected; refused
  registrations do not count; after the window, the address may register again; the addresses are not
  in the log.
* **The lock** (`Server.Http`, in this process): `prepare` answers health and a bad target without
  the state. While another request holds the lock, a post's 100 KB body is read and checked, and
  health is answered; the post is stored once the lock is free. While a post is held between
  `prepare` and `commit` (a slow request), a challenge and a registration are answered.
* **The client's address** over TCP: the server counts registrations by `127.0.0.1`; at the limit,
  `429`. (Over TLS: `tls-server`.)
-/

namespace LeanChat.Test.Server.Resources
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Server
open LeanChat.Test.Unit.KeyGen (bob contains)
open LeanChat.Test.Protocol.Attacks (alice carol keyFrom)
open LeanChat.Test.Server.Api (now jsonBody errOf armoredMessage nonceOf accessHex tcpExchange httpPost)

def reg (name : String) (k : KeyBlock) (client : String := "") : Server.Request :=
  { method := "POST", target := "/v1/users", body := jsonBody [("name", name), ("publicKey", armorKey k)], client }

def post (box msg : String) : Server.Request :=
  { method := "POST", target := s!"/v1/mailbox/{box}", body := jsonBody [("message", msg)] }

/-- Run requests in order from `st`, at `t`. -/
def runAt (t : Nat) (st : State) (reqs : List Server.Request) : State × List Response :=
  reqs.foldl (fun (st, acc) req => let (st', r) := route t st req; (st', acc ++ [r])) (st, [])

/-- Wait until `p` is resolved, at most `ms` milliseconds. -/
def waitFor (p : IO.Promise Unit) (ms : Nat) : IO Bool := do
  for _ in [0:ms / 5] do
    if ← p.isResolved then return true
    IO.sleep 5
  p.isResolved

def suite : Suite := .mk "server-resources" do
  let a ← alice
  let b ← bob
  let c ← carol
  let d ← keyFrom "Dave" 0xb0
  let boxA := hexOf (fingerprint a.pub)
  let boxB := hexOf (fingerprint b.pub)
  -- Bytes per mailbox.
  let m1 ← armoredMessage a b.pub 1 "one"
  let m2 ← armoredMessage a b.pub 2 "two"
  let m3 ← armoredMessage a b.pub 3 "six"
  let budget := m1.utf8ByteSize + m2.utf8ByteSize
  let (st, _) := runAt now { LeanChat.Test.Server.Api.serverState with limits := { maxMailboxBytes := budget } }
    [reg "alice" a.pub, reg "bob" b.pub]
  let (stB, rs) := runAt now st [post boxB m1, post boxB m2, post boxB m3, post boxA m3]
  checkEq "bytes per mailbox: two messages fit, the third would go over: 507; alice's mailbox is not affected"
    (rs.map (·.status)) [201, 201, 507, 201]
  check "the refusal says the mailbox is full, in bytes"
    (contains (errOf (rs.getD 2 (failure 0 ""))) s!"full ({budget} bytes") (errOf (rs.getD 2 (failure 0 "")))
  checkEq "the mailbox holds what fitted" (stB.mailboxBytes boxB) budget
  let tiny : State := { st with limits := { maxMailboxBytes := m1.utf8ByteSize - 1 } }
  checkEq "a message larger than the whole budget: 507, even in an empty mailbox" (route now tiny (post boxB m1)).2.status 507
  let (stB, _) := route now stB { method := "POST", target := s!"/v1/mailbox/{boxB}/challenge", fresh := nonceOf 1 }
  let delReq : Server.Request := { method := "POST", target := s!"/v1/mailbox/{boxB}/delete",
                                   body := jsonBody [("access", accessHex b (nonceOf 1) (.delete 1)), ("upto", 1)] }
  let (stB, r) := route now stB delReq
  checkEq "bob deletes what he read" r.status 200
  checkEq "room again: the third message fits" (route now stB (post boxB m3)).2.status 201
  -- Registrations per address.
  let limits : Limits := { maxRegistrations := 2, registrationWindow := 3600 }
  let ip1 := "192.0.2.1"
  let (st, rs) := runAt now ({ limits := limits } : State) [reg "alice" a.pub ip1, reg "bob" b.pub ip1, reg "carol" c.pub ip1]
  checkEq "two registrations from one address; the third: 429" (rs.map (·.status)) [201, 201, 429]
  check "the refusal says why" (contains (errOf (rs.getD 2 (failure 0 ""))) "too many registrations from your address")
    (errOf (rs.getD 2 (failure 0 "")))
  checkEq "another address is not affected" (route now st (reg "carol" c.pub "192.0.2.2")).2.status 201
  checkEq "after the window, the address may register again" (route (now + 3600) st (reg "carol" c.pub ip1)).2.status 201
  let (st2, rs) := runAt now ({ limits := limits } : State) [reg "alice" a.pub "192.0.2.3", reg "alice" b.pub "192.0.2.3",
    reg "bob" a.pub "192.0.2.3", reg "../x" c.pub "192.0.2.3", reg "bob" b.pub "192.0.2.3"]
  checkEq "refused registrations (a taken name, a registered key, an invalid name) do not count"
    (rs.map (·.status)) [201, 409, 409, 400, 201]
  checkEq "the address's third is refused" (route now st2 (reg "dave" d.pub "192.0.2.3")).2.status 429
  let logged := String.join (st2.compacted.map fun e => e.toJson.compress)
  check "the log holds no address" (!contains logged "192.0.2.3" && contains logged "alice") logged
  check "a state replayed from the log has no registration counts (a restart forgets them)"
    ((({ limits := limits } : State).applyAll st2.compacted).registrations.isEmpty)
  -- `prepare` answers what needs no state.
  let answered (req : Server.Request) : Bool := prepare now {} req matches .answer _
  check "prepare answers health, a bad target, a wrong method and an unknown endpoint itself"
    (answered { method := "GET", target := "/v1/health" } && answered { method := "GET", target := "/v1/users/a%2fb" } &&
     answered { method := "DELETE", target := "/v1/users/alice" } && answered { method := "GET", target := "/v2/x" })
  check "a post is left to commit" (!answered (post boxB m1))
  -- The lock, in this process.
  let big ← armoredMessage a b.pub 10 (String.ofList (List.replicate 100000 'x'))
  let h0 ← Server.Handler.new { log := false }
  for (n, k) in [("alice", a.pub), ("bob", b.pub)] do
    discard <| h0.respondText "POST" "/v1/users" (jsonBody [("name", n), ("publicKey", armorKey k)]) "127.0.0.1"
  let prepared ← IO.Promise.new
  let healthDone ← IO.Promise.new
  let lockHeld ← IO.Promise.new
  let h := { h0 with onPrepared := some fun p => match p with
    | .post .. => prepared.resolve ()
    | _ => pure () }
  let holder ← IO.asTask (prio := .dedicated) do
    h.state.atomically do
      lockHeld.resolve ()
      let p ← waitFor prepared 30000
      let hd ← waitFor healthDone 30000
      pure (p, hd)
  discard <| waitFor lockHeld 30000
  let poster ← IO.asTask (prio := .dedicated) (h.respondText "POST" s!"/v1/mailbox/{boxB}" (jsonBody [("message", big)]))
  let r ← h.respondText "GET" "/v1/health" ""
  healthDone.resolve ()
  checkEq "health is answered while another request holds the lock" r.status 200
  match holder.get with
  | .ok (p, _) =>
    check "a 100 KB post is read and checked while another request holds the lock" p
  | .error e => check "the lock holder" false (toString e)
  match poster.get with
  | .ok r => checkEq "once the lock is free, the post is stored" r.status 201
  | .error e => check "the post" false (toString e)
  -- A slow request between prepare and commit holds nobody up.
  let entered ← IO.Promise.new
  let go ← IO.Promise.new
  let h := { h0 with onPrepared := some fun p => match p with
    | .post .. => do entered.resolve (); discard <| waitFor go 30000
    | _ => pure () }
  let slow ← IO.asTask (prio := .dedicated) (h.respondText "POST" s!"/v1/mailbox/{boxB}" (jsonBody [("message", m1)]))
  discard <| waitFor entered 30000
  let r1 ← h.respondText "POST" s!"/v1/mailbox/{boxB}/challenge" ""
  let r2 ← h.respondText "POST" "/v1/users" (jsonBody [("name", "carol"), ("publicKey", armorKey c.pub)]) "127.0.0.1"
  let slowDone ← IO.hasFinished slow
  go.resolve ()
  check "while a slow post waits outside the lock, a challenge and a registration are answered"
    (r1.status == 201 && r2.status == 201 && !slowDone) s!"{r1.status} {r2.status} {slowDone}"
  match slow.get with
  | .ok r => checkEq "then the slow post is stored" r.status 201
  | .error e => check "the slow post" false (toString e)
  -- The client's address, over TCP.
  let seen ← IO.mkRef ([] : List String)
  let hs ← Server.Handler.new { port := 0, log := false, limits := { maxRegistrations := 1 } }
  let hs := { hs with onPrepared := some fun p => match p with
    | .register client _ => seen.modify (· ++ [client])
    | _ => pure () }
  let (server, addr) ← Std.Async.Async.block hs.serve
  let port := match addr with
    | .v4 x => x.port
    | .v6 x => x.port
  try
    let r1 ← tcpExchange port (httpPost "/v1/users" (jsonBody [("name", "alice"), ("publicKey", armorKey a.pub)]))
    let r2 ← tcpExchange port (httpPost "/v1/users" (jsonBody [("name", "bob"), ("publicKey", armorKey b.pub)]))
    checkEq "over TCP, the server counts registrations by the client's address" (← seen.get) ["127.0.0.1", "127.0.0.1"]
    check "at the limit (1), the second registration from 127.0.0.1: 429"
      (r1.startsWith "HTTP/1.1 201" && r2.startsWith "HTTP/1.1 429") (r1 ++ r2)
  finally
    Std.Async.Async.block server.shutdown

end LeanChat.Test.Server.Resources
