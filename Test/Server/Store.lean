import LeanChat.Server.Http
import Test.Framework
import Test.Util
import Test.Server.Api

/-!
The server's log (Stage 19).

* `server-store`: the events the API makes, replayed, rebuild its state (`route_log`, checked on a
  run); the log reads back through JSON; a torn last line is dropped, a damaged line refused with its
  number; compaction keeps the state. Then on disk, through the HTTP handler: a handler loading the same
  data directory sees the users and the mailboxes, and ids continue where they stopped; a torn last
  line; a damaged log refuses to load; a smaller mailbox cap shrinks the log.
-/

namespace LeanChat.Test.Server.Store
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol.Concrete LeanChat.Server
open LeanChat.Test.Unit.KeyGen (bob contains)
open LeanChat.Test.Protocol.Attacks (alice)
open LeanChat.Test.Server.Api (now jsonBody armoredMessage exchange httpPost httpGet)

/-- A state as the events that rebuild it, rendered (with each mailbox's next id, Stage 49): equal for
    states the API cannot tell apart. -/
def snapshot (st : State) : String := String.join (st.compacted.map Event.render)

/-- Run requests with `handle`, applying and collecting their events. -/
def runEvents (st : State) (reqs : List Server.Request) : State × List Event :=
  reqs.foldl (fun (st, es) req => let (e, _) := handle now st req; (st.applyAll e.toList, es ++ e.toList)) (st, [])

def lineCount (path : System.FilePath) : IO Nat := do
  return ((← IO.FS.readFile path).splitOn "\n").filter (!·.isEmpty) |>.length

/-- A handler on `dir`; it is dropped when the call returns, which closes its log. -/
def withData {α : Type} (dir : System.FilePath) (limits : Limits) (act : Server.Handler → IO α) : IO α := do
  act (← Server.Handler.new { log := false, dataDir := some dir, limits })

/-- Append `text` to `path`; the file is closed when this returns. -/
def appendRaw (path : System.FilePath) (text : String) : IO Unit := do
  let h ← IO.FS.Handle.mk path .append
  h.putStr text
  h.flush

def statusOf (r : String) : Nat := ((r.drop 9).take 3).toString.toNat!

def storeSuite : Suite := .mk "server-store" do
  let a ← alice
  let b ← bob
  let boxA := hexOf (fingerprint a.pub)
  let boxB := hexOf (fingerprint b.pub)
  let reg (name : String) (k : KeyBlock) : Server.Request :=
    { method := "POST", target := "/v1/users", body := jsonBody [("name", name), ("publicKey", armorKey k)] }
  let post (box msg : String) : Server.Request :=
    { method := "POST", target := s!"/v1/mailbox/{box}", body := jsonBody [("message", msg)] }
  let m1 ← armoredMessage a b.pub 1 "one"
  let m2 ← armoredMessage b a.pub 2 "two"
  let m3 ← armoredMessage a b.pub 3 "three"
  let (st, events) := runEvents {} [reg "alice" a.pub, reg "bob" b.pub, post boxB m1, post boxA m2,
    post boxB m3, reg "alice" b.pub, post boxB "junk", { method := "GET", target := s!"/v1/mailbox/{boxB}" }]
  checkEq "the changes: two users, three messages (refusals and reads change nothing)" events.length 5
  checkEq "replaying the events rebuilds the state" (snapshot (({} : State).applyAll events)) (snapshot st)
  let text := String.join (events.map Event.render)
  match parseLog text with
  | .ok (es, torn) =>
    checkEq "the log reads back (JSON lines)" (snapshot (({} : State).applyAll es), torn) (snapshot st, false)
  | .error e => check "the log reads back" false e
  match parseLog (text ++ "{\"event\":\"mess") with
  | .ok (es, torn) => checkEq "a torn last line is dropped" (es.length, torn) (5, true)
  | .error e => check "a torn last line is dropped" false e
  let lines := text.splitOn "\n"
  check "a damaged line is refused, with its number"
    (match parseLog ("\n".intercalate (lines.set 1 "{\"event\":\"user\"}")) with
     | .error e => contains e "line 2"
     | .ok _ => false)
  check "an unknown event is refused"
    (match parseLog "{\"event\":\"delete\"}\n" with
     | .error e => contains e "unknown event"
     | .ok _ => false)
  check "not JSON is refused" (parseLog "hello\n" matches .error _)
  checkEq "blank lines are skipped" ((parseLog ("\n" ++ text ++ "\n")).toOption.map (·.1.length)) (some 5)
  -- Compaction: a mailbox holding at most 2 refuses the third post (Stage 49: nothing is dropped);
  -- the compacted log (users, each mailbox's next id, messages) rebuilds the same state.
  let (capped, _) := runEvents { limits := { maxMailbox := 2 } } [reg "alice" a.pub, reg "bob" b.pub,
    post boxB m1, post boxA m2, post boxB m3, post boxB m1]
  checkEq "compacted: two users, two next ids, three messages (the fourth was refused)" capped.compacted.length 7
  checkEq "the compacted log rebuilds the same state"
    (snapshot (({ limits := { maxMailbox := 2 } } : State).applyAll capped.compacted)) (snapshot capped)
  checkEq "ids per mailbox" (capped.nextIdOf boxB, capped.nextIdOf boxA) (3, 2)
  -- A mailbox emptied by a delete keeps its next id through compaction: ids never repeat.
  let emptied := capped.apply (.deleted boxB "00" 2)
  checkEq "emptied, then compacted and replayed: the next id is still 3"
    ((({} : State).applyAll emptied.compacted).nextIdOf boxB, (emptied.mailbox boxB).size) (3, 0)
  checkEq "challenges and reads are not written to the log; the rest is"
    ([Event.challenged boxB "00" 1 2, .read "00", .deleted boxB "00" 1, .idsFrom boxB 3].map (·.durable))
    [false, false, true, true]
  checkEq "a delete and a next id read back from the log"
    ((parseLog (String.join ([Event.deleted boxB "ab" 7, .idsFrom boxB 9].map Event.render))).toOption.map
      fun (es, _) => es.map Event.render)
    (some ([Event.deleted boxB "ab" 7, .idsFrom boxB 9].map Event.render))
  -- On disk, through the HTTP handler.
  let dir ← IO.FS.createTempDir
  try
    let log := logPath dir
    withData dir {} fun h => do
      for (name, k) in [("alice", a.pub), ("bob", b.pub)] do
        discard <| exchange h (httpPost "/v1/users" (jsonBody [("name", name), ("publicKey", armorKey k)]))
      discard <| exchange h (httpPost s!"/v1/mailbox/{boxB}" (jsonBody [("message", m1)]))
    checkEq "the log: one line per change" (← lineCount log) 3
    let (note, r1, r2, r3) ← withData dir {} fun h => do
      pure (h.loadNote, ← exchange h (httpGet "/v1/users/alice"),
        ← exchange h (httpGet s!"/v1/mailbox/{boxB}"),
        ← exchange h (httpPost s!"/v1/mailbox/{boxB}" (jsonBody [("message", m3)])))
    check "loading the directory again: what it found" (contains note "2 user(s), 1 message(s)") note
    check "the users are back" (statusOf r1 == 200 && contains r1 boxA) r1
    check "an unsigned read of the mailbox: 401" (statusOf r2 == 401) r2
    check "ids continue where they stopped (the next message is 2)" (statusOf r3 == 201 && contains r3 "\"id\":2") r3
    -- A torn last line: dropped, and the log is rewritten whole.
    appendRaw log "{\"event\":\"message\",\"mailb"
    let note ← withData dir {} fun h => pure h.loadNote
    check "a torn last line: dropped, and said so" (contains note "incomplete last line" && contains note "2 message(s)") note
    check "the log is rewritten without it" ((← IO.FS.readFile log).endsWith "\n")
    -- A smaller cap at the next start: nothing is dropped (the mailbox refuses posts until read).
    let note ← withData dir { maxMailbox := 1 } fun h => pure h.loadNote
    check "a smaller mailbox cap: no message is dropped" (contains note "2 message(s)") note
    checkEq "and the log is compacted: two users, the next id, two messages" (← lineCount log) 5
    -- A damaged log is refused.
    IO.FS.writeFile log "{\"event\":\"user\",\"name\":\"x\"}\n"
    let r ← (withData dir {} fun _ => pure ()).toBaseIO
    check "a damaged log: the server does not start" (match r with
      | .error e => contains (toString e) "line 1"
      | .ok _ => false)
  finally
    IO.FS.removeDirAll dir

end LeanChat.Test.Server.Store
