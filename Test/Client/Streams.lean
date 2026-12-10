import LeanChat.Client.Online
import LeanChat.Server.Http
import Test.Framework
import Test.Util
import Test.Client.Online
import Test.Client.Offline

/-!
Streams per receiving key (Stage 47, red-team finding F2; `docs/PLAN.md` D26, D27).

* `streams` (pure): Bob reads with his key B, rotates to B', and Alice numbers her messages to B'
  from 0 again: they are delivered, not called replays (F2, consequence 1). Messages to B and to B'
  interleaved by the server are each delivered in their own order (consequence 2). A message held
  for B is not retried with B' when B' reaches the same number, and is released by B's next
  message (consequence 3). A skip is per stream. A held message that fails when its turn comes
  (sealed to another key, or stale) is reported rejected, never dropped silently (D27), and every
  message held before `release` is still held, reported, or covered by the inbox
  (`release_accounted`, checked on these runs). File formats: inbox version 3 (archived counters
  per stream) round-trips; a version-2 inbox (counters per sender, skips without `toFpr`) is placed
  into streams, and a skip that fits no stream, or two, is refused; held messages without `toFpr`
  are placed by the key that opens them.
* `streams-online` (against the server in this process): the report's live reproduction. Alice
  sends Bob two messages, Bob reads them, Alice sends a third (in flight to his old key), Bob
  rotates, Alice sends two more (to his new key, numbered 1 and 2 again). Bob's `inbox` shows all
  five, rejects none, and his counters are per key.
-/

namespace LeanChat.Test.Client.Streams
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Client
open LeanChat.Test.Unit.KeyGen (bob created contains)
open LeanChat.Test.Protocol.Attacks (alice orThrow idOf text)
open LeanChat.Test.Client.Offline (contactOf)
open LeanChat.Test.Client.Online (lc fprOf)

/-- The texts of the messages a state shows, in order. -/
def texts (st : State) : List String := st.messages.map (·.env.text)

/-- What `release_accounted` says, checked on one run: every message held before is still held, or
    reported, or its number is in the inbox. -/
def accounted (before : State) (r : State × List Released) : Bool :=
  before.held.all fun h =>
    r.1.held.contains h || r.2.any (·.held == h) || decide (h.seq < r.1.next h.toFpr h.fromFpr)

def streamsSuite : Suite := .mk "streams" do
  let a ← alice
  let b ← bob
  let b2 ← KeyGen.generateIO (Bytes.toList (Bytes.ofString "Bob <bob@example.org> (new key)"))
  let rnd ← EncryptionRandomness.generate
  let cs := [contactOf "alice" a]
  let fa := fingerprint a.pub
  let fb := fingerprint b.pub
  let fb2 := fingerprint b2.pub
  let now := created + 10
  let toB (i : Nat) := orThrow "compose" (compose a b.pub (idOf (100 + i)) i created rnd (text s!"old {i}"))
  let toB2 (i : Nat) := orThrow "compose" (compose a b2.pub (idOf (200 + i)) i created rnd (text s!"new {i}"))
  let o0 ← toB 0
  let o1 ← toB 1
  let o2 ← toB 2
  let o3 ← toB 3
  let n0 ← toB2 0
  let n1 ← toB2 1
  let n2 ← toB2 2
  -- Consequence 1: after Bob's rotation, Alice's messages to his new key start at 0 again.
  let s := acceptAll b cs now {} [o0, o1]
  let (s, d, _) := receiveOne b2 cs now s n0
  check "F2.1: after Bob's rotation, Alice's message 1 to his new key: delivered, not a replay"
    (d matches .delivered _)
  -- Consequence 2: the two streams interleaved by the server, each delivered in its own order.
  let s := [(b, o2), (b2, n1), (b, o3), (b2, n2)].foldl (fun st (k, w) => (receiveOne k cs now st w).1) s
  checkEq "F2.2: interleaved streams, all delivered in the order they arrived"
    (texts s) ["old 0", "old 1", "new 0", "old 2", "new 1", "old 3", "new 2"]
  checkEq "each stream has its own counter" (s.next fb fa, s.next fb2 fa, s.next fb2 fb) (4, 3, 0)
  check "the invariant holds" (decide s.Inv)
  checkEq "the same message to each key again: replays"
    ((accept b cs now s o1).2, (accept b2 cs now s n1).2) (.rejected .replay, .rejected .replay)
  checkEq "messages to B read with B': refused (not for this key), counters unchanged"
    ((accept b2 cs now s o3).2 matches .rejected _, (accept b2 cs now s o3).1 == s) (true, true)
  -- Consequence 3: a message to B held; B' reaching the same number does not retry it.
  let t := acceptAll b cs now {} [o0]
  let (t, d, _) := receiveOne b cs now t o2
  checkEq "message 3 to B, before message 2: held" d (.held "alice" 1 2)
  checkEq "held with the key it was sealed to" (t.held.map (·.toFpr)) [fb]
  let t := acceptAll b2 cs now t [n0, n1]
  checkEq "B' delivers its messages 1 and 2" (texts t) ["old 0", "new 0", "new 1"]
  checkEq "F2.3: the message held for B is still held, and B's counter unchanged"
    (t.held.length, t.next fb fa, t.next fb2 fa) (1, 1, 2)
  let r := release b2 cs now 5 t
  checkEq "release with B' leaves it alone" (r.1.held, r.2.length) (t.held, 0)
  let (t, d, rel) := receiveOne b cs now t o1
  checkEq "B's message 2 arrives: delivered, then the held message 3"
    ((match d with | .delivered d => d.env.text | _ => ""), (deliveredOf rel).map (·.env.text), t.held.length)
    ("old 1", ["old 2"], 0)
  -- A skip is per stream.
  let u := acceptAll b cs now {} [o0]
  let (u, _, _) := receiveOne b2 cs now u n1
  checkEq "a message to B' held" (u.held.map (·.stream)) [(fa, fb2)]
  checkEq "skip with key B: nothing held for B, no gap" ((skip b cs now u fa).map (·.2.1)) none
  match skip b2 cs now u fa with
  | some (u', gap, rel) =>
    checkEq "skip with key B': the gap is message 1 to B'; message 2 shown" (gap, (deliveredOf rel).map (·.env.text))
      ((0, 1), ["new 1"])
    checkEq "B's counter is unchanged by the skip" (u'.next fb fa, u'.next fb2 fa) (1, 2)
    check "the invariant holds after the skip" (decide u'.Inv)
  | none => check "skip with key B'" false
  -- D27: a held message that fails in its turn is reported, not dropped.
  let v : State := { held := [⟨fa, fb2, 0, o0⟩] }
  let rv := release b2 cs now 3 v
  check "D27: a held message that B' cannot open, in its turn: reported rejected, with the reason"
    (rv.2.map (match · with | .rejected h _ => some h.seq | _ => none) == [some 0] && rv.1.held.isEmpty)
  check "release_accounted: everything held is accounted for" (accounted v rv)
  let w ← orThrow "compose" (compose a b.pub (idOf 300) 1 created rnd (text "stale by its turn"))
  let fresh0 ← orThrow "compose" (compose a b.pub (idOf 301) 0 (created + maxAge) rnd (text "fresh first"))
  let x := (receiveOne b cs now {} w).1
  let later := created + maxAge + 1
  let x1 := (accept b cs later x fresh0).1
  let rx := release b cs later 3 x1
  check "D27: a held message stale by its turn: reported rejected as stale"
    (rx.2.map (match · with | .rejected h r => some (h.seq, r) | _ => none) == [some (1, .stale)])
  check "release_accounted on that run" (accounted x1 rx)
  -- The F2.3 run: B's message 2 accepted, then release with B delivers the held message 3; the
  -- message held for B' stays.
  let y := (receiveOne b2 cs now (receiveOne b cs now (acceptAll b cs now {} [o0]) o2).1 n1).1
  let y1 := (accept b cs now y o1).1
  let ry := release b cs now 3 y1
  checkEq "release with B: message 3 to B delivered, message 2 to B' still held"
    ((deliveredOf ry.2).map (·.env.text), ry.1.held.map (·.stream)) (["old 2"], [(fa, fb2)])
  check "release_accounted on the F2.3 run" (accounted y1 ry)
  -- File formats: version 3 round-trips, with archived counters per stream.
  let (sa, _) := s.archive 3
  match parseInboxFile (renderInbox sa.inbox sa.archived) with
  | .ok (.v3 es ar) =>
    checkEq "inbox version 3: entries and archived counters round-trip" (es, ar) (sa.inbox, sa.archived)
    checkEq "archived counters per stream" (ar.get (fa, fb), ar.get (fa, fb2)) (2, 1)
  | _ => check "inbox version 3 round-trip" false
  checkEq "an unknown inbox version: refused"
    ((parseInboxFile "{\"version\":9,\"archived\":[]}\n") matches .error _) true
  -- A version-2 inbox: no version line, counters per sender, skips without `toFpr`.
  let three := acceptAll b cs now {} [o0, o1, o2]
  let (three, _) := three.archive 2
  let v2skip := Lean.Json.mkObj [("skip", true), ("from", "alice"), ("fromFpr", hexOf fa), ("first", 3),
    ("upto", 5)]
  let v2text := (Lean.Json.mkObj [("archived", (Counters.mk [(fa, 2)]).toJson)]).compress ++ "\n" ++
    renderEntries three.inbox ++ v2skip.compress ++ "\n"
  match parseInboxFile v2text with
  | .ok (.v2 es ar) =>
    match migrateInbox fb2 es ar with
    | .ok (es', ar') =>
      checkEq "version 2: the skip goes to the stream it continues (Alice to B)"
        (es'.getLast?, ar'.get (fa, fb)) (some (.skip "alice" fa fb 3 5), 2)
      check "version 2, migrated: the invariant holds" (decide ({ inbox := es', archived := ar' } : State).Inv)
    | .error e => check "version 2 migration" false e
  | _ => check "version 2 parses as version 2" false
  let one (k : SecretKeyBlock) (w : List UInt8) : List Entry := (receiveOne k cs now {} w).1.inbox
  let skipAt (n : Nat) := (Entry.fromJson? (Lean.Json.mkObj [("skip", true), ("from", "alice"),
    ("fromFpr", hexOf fa), ("first", n), ("upto", (n + 1 : Nat))])).toOption.get!
  checkEq "version 2: a skip that fits two streams is refused"
    ((migrateInbox fb2 (one b o0 ++ one b2 n0 ++ [skipAt 1]) {}) matches .error _) true
  checkEq "version 2: a skip that fits no stream is refused"
    ((migrateInbox fb2 (one b2 n0 ++ [skipAt 5]) {}) matches .error _) true
  -- Held messages without `toFpr`.
  let oldHeld := (Lean.Json.mkObj [("fromFpr", hexOf fa), ("seq", 2), ("message", hexOf o2)]).compress
  match parseHeld oldHeld with
  | .ok [h] =>
    checkEq "a held message from before Stage 47: no toFpr" h.toFpr []
    checkEq "placed with the key that opens it (B, a former key)" (placeHeld [b2, b] cs h).toFpr fb
    checkEq "one no key opens: placed with the current key (reported when retried)"
      (placeHeld [b2, b] cs { h with wire := [1, 2, 3] }).toFpr fb2
  | _ => check "held messages from before Stage 47 parse" false

def onlineSuite : Suite := .mk "streams-online" do
  let (server, addr) ← Std.Async.Async.block (LeanChat.Server.start { port := 0, log := false })
  let port := match addr with
    | .v4 a => a.port
    | .v6 a => a.port
  let url := s!"http://127.0.0.1:{port}"
  let home ← IO.FS.createTempDir
  try
    for (p, uid) in [("alice", "Alice <alice@example.org>"), ("bob", "Bob <bob@example.org>")] do
      let (c, _, err) ← lc home p Commands.keygen [uid]
      unless c == 0 do check s!"keygen {p}" false err
      let (c, _, err) ← lc home p Commands.«register» [p, "--server", url]
      unless c == 0 do check s!"register {p}" false err
    let fa ← fprOf home "alice"
    let fb ← fprOf home "bob"
    discard <| lc home "bob" Commands.contactWithFetch ["fetch", "alice", "--fingerprint", hexOf fa]
    discard <| lc home "alice" Commands.contactWithFetch ["fetch", "bob", "--fingerprint", hexOf fb]
    discard <| lc home "alice" Commands.send ["bob", "hello 1"]
    discard <| lc home "alice" Commands.send ["bob", "hello 2"]
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "bob reads alice's first two messages" (c == 0 && contains out "hello 1" && contains out "hello 2")
      (out ++ err)
    discard <| lc home "alice" Commands.send ["bob", "in flight to the old key"]
    let (c, out, err) ← lc home "bob" Commands.«rotate» []
    check "bob rotates" (c == 0 && contains out "published the rotation notice") (out ++ err)
    let fb2 ← fprOf home "bob"
    let (c, out, err) ← lc home "alice" Commands.send ["bob", "after rotation 1"]
    check "alice's send adopts bob's rotation" (c == 0 && contains out "bob moved") (out ++ err)
    discard <| lc home "alice" Commands.send ["bob", "after rotation 2"]
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "F2 reproduction: bob's inbox shows the message to his old key and both to his new key"
      (c == 0 && contains out "in flight to the old key" && contains out "after rotation 1" &&
        contains out "after rotation 2") (out ++ err)
    check "nothing is called a replay, nothing rejected" (!contains err "replay" && !contains err "rejected") err
    let p ← Profile.resolve (some home.toString) (some "bob")
    let st ← p.loadState
    checkEq "bob's counters for alice, per key: 3 at the old key, 2 at the new"
      (st.next fb fa, st.next fb2 fa) (3, 2)
    check "bob's inbox file is version 3" (contains (← IO.FS.readFile p.inboxPath) "\"version\":3")
  finally
    IO.FS.removeDirAll home
    Std.Async.Async.block server.shutdown

end LeanChat.Test.Client.Streams
