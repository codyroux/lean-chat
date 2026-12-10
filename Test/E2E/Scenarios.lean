import LeanChat.Client.Online
import Test.Framework
import Test.Util
import Test.Client.Offline
import Test.Client.Online
import Test.Server.Api
import Test.Protocol.Attacks
import Test.E2E.Evil

/-!
End-to-end tests (Stage 19): `lean-chat` processes in a temporary home, three profiles (alice, bob,
carol) that register and pin each other by fingerprint.

* `e2e`: against a `lean-chat-server` process with `--data` in a temporary directory.
  * The happy path: messages between all three, each shown once.
  * Forwarding: bob, a user turned attacker, decrypts alice's message to him and encrypts her signed
    message again to carol. Carol's client rejects it (check 5) and does not show it.
  * Restart: the server is stopped and started again on the same port and data directory. A message
    sent before is delivered after, users are still registered, and ids continue (a message sent
    after the restart is not hidden behind bob's cursor).
  * Concurrent clients: two `inbox` processes on bob's profile at once, three times. Each message is
    shown by exactly one of them; the other finds nothing new, or is refused because the profile is
    in use. Bob's inbox on disk holds every message once.
* `e2e-https` (Stage 21): the chat over HTTPS, against `lean-chat-server --tls-cert --tls-key`: alice
  checks the server by the pin it announces, bob by its certificate as CA (`https://localhost`).
  Refused: no pin or CA, another pin (nothing registered), a pin for an `http://` server, another pin
  given later on the command line. Both remember how to check the server (`server.json`).
* `e2e-evil`: against the evil server (`Test.E2E.Evil`), running in this process.
  * Tampering: a changed byte; rejected (check 1), not shown.
  * Injection: something that is not a message, a message from mallory (not a contact), mallory
    signing as alice, and alice's message to carol put in bob's mailbox: all rejected, none shown.
  * Replay within a session: each message twice in the same page; shown once.
  * Replay after the client restarts: the server ignores the cursor and sends the whole mailbox
    again to a new `inbox` process. Nothing shown before is shown again. The one message shown is
    the genuine copy of the message tampered with earlier: a rejected copy is not recorded as seen,
    so it does not stop the real message. A new message among the old ones is shown once.
  * A server that never advances `next`: `inbox` stops, and shows nothing.
  * At the end, bob's inbox on disk holds exactly the genuine messages, once each.

Every client run has a time limit (a hang is a failure, not a stuck test run).
-/

namespace LeanChat.Test.E2E
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Client
open LeanChat.Test.Unit.KeyGen (contains)
open LeanChat.Test.Client.Offline (exe)
open LeanChat.Test.Client.Online (fprOf)
open LeanChat.Test.Server.Api (serverExe)
open LeanChat.Test.Protocol.Attacks (mallory text idOf orThrow)

/-- A `lean-chat-server serve --data` process. -/
structure ServerProc where
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }
  url : String
  /-- With TLS: the pin the server announced. -/
  pin : Option String := none

/-- Start `lean-chat-server serve --data DIR`, with `extra` arguments (e.g. `--tls-cert`, `--tls-key`). -/
def spawnServer (dir : System.FilePath) (port : Nat := 0) (extra : Array String := #[]) : IO ServerProc := do
  let child ← IO.Process.spawn {
    cmd := serverExe.toString
    args := #["serve", "--port", toString port, "--quiet", "--data", dir.toString] ++ extra
    stdin := .null, stdout := .piped, stderr := .piped }
  let line ← child.stdout.getLine
  let url := line.trimAscii.toString.replace "lean-chat-server listening on " ""
  unless url.startsWith "http://127.0.0.1:" || url.startsWith "https://127.0.0.1:" do
    let err ← child.stderr.readToEnd
    discard child.wait
    throw (IO.userError s!"the server did not start: {line}{err}")
  -- With TLS the next line is "TLS key pin (clients use: --server-pin 'PIN')".
  let pin ← if url.startsWith "https://" then do
      let l ← child.stdout.getLine
      pure (((l.splitOn "'").drop 1).head?)
    else pure none
  return { child, url, pin }

def ServerProc.stop (s : ServerProc) : IO Unit := do
  s.child.kill
  discard s.child.wait

def portOf (url : String) : Nat := ((url.splitOn ":").getLast?.bind String.toNat?).getD 0

/-- Run `lean-chat ARGS --home HOME --profile PROFILE`, with a time limit: past it the process is
    killed and the exit code is 124. -/
def run (home : System.FilePath) (profile : String) (args : List String) (ms : Nat := 60000) :
    IO IO.Process.Output := do
  let child ← IO.Process.spawn {
    cmd := exe.toString
    args := (args ++ ["--home", home.toString, "--profile", profile]).toArray
    stdin := .null, stdout := .piped, stderr := .piped }
  let out ← IO.asTask child.stdout.readToEnd (prio := .dedicated)
  let err ← IO.asTask child.stderr.readToEnd (prio := .dedicated)
  let deadline := (← IO.monoMsNow) + ms
  let mut code : Option UInt32 := none
  repeat
    code ← child.tryWait
    if code.isSome || (← IO.monoMsNow) > deadline then break
    IO.sleep 20
  match code with
  | some exitCode => return { exitCode, stdout := ← IO.ofExcept out.get, stderr := ← IO.ofExcept err.get }
  | none =>
    child.kill
    discard child.wait
    return { exitCode := 124, stdout := ← IO.ofExcept out.get,
             stderr := (← IO.ofExcept err.get) ++ s!"\n(killed after {ms} ms)" }

def count (s sub : String) : Nat := (s.splitOn sub).length - 1

def expect (what : String) (o : IO.Process.Output) (code : UInt32 := 0) (has : String := "") : TestM Unit :=
  check what (o.exitCode == code && (has.isEmpty || contains (o.stdout ++ o.stderr) has))
    s!"exit {o.exitCode}: {o.stdout}{o.stderr}"

/-- Create the profiles, register them on `url`, and have each pin every other by fingerprint. -/
def setup (home : System.FilePath) (url : String) (names : List String) : TestM Unit := do
  for n in names do
    expect s!"keygen {n}" (← run home n ["keygen", s!"{n} <{n}@example.org>"])
    expect s!"register {n}" (← run home n ["register", n, "--server", url])
  for n in names do
    for m in names do
      if n != m then
        let o ← run home n ["contact", "fetch", m, "--fingerprint", hexOf (← fprOf home m)]
        unless o.exitCode == 0 do check s!"{n} pins {m}" false (o.stdout ++ o.stderr)

def profile (home : System.FilePath) (name : String) : IO Profile := Profile.resolve (some home.toString) (some name)

def serverOf (url : String) : IO Remote.Server := IO.ofExcept ((Remote.Server.parse url).mapError IO.userError)

def armored (w : List UInt8) : String := Armor.encode { kind := .message, data := Bytes.ofList w }

/-- The texts in a profile's inbox on disk, in order. -/
def inboxTexts (home : System.FilePath) (name : String) : IO (List String) := do
  return (← (← profile home name).loadState).messages.map (·.env.text)

/-! ## Against a real server process -/

def honestSuite : Suite := .mk "e2e" do
  let data ← IO.FS.createTempDir
  let home ← IO.FS.createTempDir
  let srvRef ← IO.mkRef (none : Option ServerProc)
  try
    let srv ← spawnServer data
    srvRef.set (some srv)
    let url := srv.url
    setup home url ["alice", "bob", "carol"]
    let _fb ← fprOf home "bob"
    let fc ← fprOf home "carol"
    -- The happy path.
    expect "alice sends to bob" (← run home "alice" ["send", "bob", "hello bob, from alice"]) (has := "sent to 'bob'")
    expect "carol sends to bob" (← run home "carol" ["send", "bob", "hello bob, from carol"])
    expect "bob sends to alice" (← run home "bob" ["send", "alice", "hello alice, from bob"])
    let o ← run home "bob" ["inbox"]
    check "bob's inbox: both messages, each once, with their senders"
      (o.exitCode == 0 && count o.stdout "hello bob, from alice" == 1 && count o.stdout "hello bob, from carol" == 1 &&
       contains o.stdout "From alice" && contains o.stdout "From carol") (o.stdout ++ o.stderr)
    expect "alice's inbox: bob's message" (← run home "alice" ["inbox"]) (has := "hello alice, from bob")
    expect "carol's inbox: nothing" (← run home "carol" ["inbox"]) (has := "no new messages")
    expect "bob's inbox again: nothing new" (← run home "bob" ["inbox"]) (has := "no new messages")
    -- Forwarding: bob encrypts alice's signed message to him again, to carol.
    expect "alice sends bob a message for him only" (← run home "alice" ["send", "bob", "for bob only"])
    let rs ← serverOf url
    let bobKey ← (← profile home "bob").loadSecret
    let carolPub := (← (← profile home "carol").loadSecret).pub
    -- Bob's client deletes what it has read (Stage 49): take the message before.
    let some last := (← Remote.fetch rs bobKey 0 500).messages.getLast?
      | check "bob's mailbox has the message" false
    expect "bob reads it" (← run home "bob" ["inbox"]) (has := "for bob only")
    let w ← IO.ofExcept ((decodeWire last.message).mapError IO.userError)
    let signed ← orThrow "bob opens alice's message" (unsealBytes bobKey w)
    let fwd ← orThrow "bob encrypts it to carol" (sealSigned carolPub (← EncryptionRandomness.generate) signed)
    discard <| Remote.post rs (hexOf fc) (armored fwd)
    let o ← run home "carol" ["inbox"]
    check "carol's inbox: the forwarded message is rejected (addressed to someone else), not shown"
      (o.exitCode == 1 && contains o.stderr "addressed to someone else" && !contains o.stdout "for bob only")
      (o.stdout ++ o.stderr)
    -- Restart: same port, same data directory.
    expect "alice sends a message bob has not read yet" (← run home "alice" ["send", "bob", "sent before the restart"])
    srv.stop
    srvRef.set none
    let srv2 ← spawnServer data (port := portOf url)
    srvRef.set (some srv2)
    checkEq "the server is back on the same URL" srv2.url url
    expect "after the restart, bob's inbox has the message sent before" (← run home "bob" ["inbox"])
      (has := "sent before the restart")
    expect "alice sends after the restart" (← run home "alice" ["send", "bob", "sent after the restart"])
    expect "bob's inbox has it: ids continue, so his cursor does not hide it" (← run home "bob" ["inbox"])
      (has := "sent after the restart")
    expect "the users are still registered" (← run home "carol" ["register", "carol"]) (has := "already registered")
    -- Two inbox processes on one profile, at once.
    let mut refused := 0
    for round in [1:4] do
      let texts := (List.range 3).map (s!"round {round} message {· + 1}")
      for t in texts do
        expect s!"alice sends '{t}'" (← run home "alice" ["send", "bob", t])
      let t1 ← IO.asTask (run home "bob" ["inbox"]) (prio := .dedicated)
      let t2 ← IO.asTask (run home "bob" ["inbox"]) (prio := .dedicated)
      let o1 ← IO.ofExcept t1.get
      let o2 ← IO.ofExcept t2.get
      let both := o1.stdout ++ o2.stdout
      check s!"round {round}: each message shown by exactly one of the two processes"
        (texts.all (count both · == 1)) s!"first: {o1.stdout}{o1.stderr}\nsecond: {o2.stdout}{o2.stderr}"
      for o in [o1, o2] do
        let inUse := o.exitCode == 1 && contains o.stderr "in use by another lean-chat process"
        if inUse then refused := refused + 1
        check s!"round {round}: each process succeeds, or is refused because the profile is in use"
          (o.exitCode == 0 || inUse) (o.stdout ++ o.stderr)
    IO.println s!"    concurrent inbox: {refused} of 6 processes found the profile in use"
    checkEq "bob's inbox on disk: every message once, in order" (← inboxTexts home "bob")
      (["hello bob, from alice", "hello bob, from carol", "for bob only", "sent before the restart",
        "sent after the restart"] ++
       ((List.range 3).flatMap fun r => (List.range 3).map fun i => s!"round {r + 1} message {i + 1}"))
    check "the server's log is in the data directory" (← (data / "log.jsonl").pathExists)
  finally
    if let some s ← srvRef.get then s.stop
    IO.FS.removeDirAll home
    IO.FS.removeDirAll data

/-! ## Against the evil server -/

def evilSuite : Suite := .mk "e2e-evil" do
  let (evil, server, url) ← Evil.start
  let home ← IO.FS.createTempDir
  try
    setup home url ["alice", "bob", "carol"]
    let fa ← fprOf home "alice"
    let fb ← fprOf home "bob"
    let fc ← fprOf home "carol"
    let boxB := hexOf fb
    let bobPub := (← (← profile home "bob").loadSecret).pub
    expect "control: alice sends, the evil server is honest for now" (← run home "alice" ["send", "bob", "genuine 1"])
    expect "control: bob's inbox shows it" (← run home "bob" ["inbox"]) (has := "genuine 1")
    -- Tampering.
    expect "alice sends" (← run home "alice" ["send", "bob", "tampered in transit"])
    evil.mode.set .tamper
    let o ← run home "bob" ["inbox"]
    check "a tampered message: rejected (cannot decrypt), not shown"
      (o.exitCode == 1 && contains o.stderr "cannot decrypt" && !contains o.stdout "tampered in transit") (o.stdout ++ o.stderr)
    evil.mode.set .honest
    -- Injection.
    let m ← mallory
    let now ← KeyGen.now
    evil.inject boxB "this is not a message"
    let fromMallory ← orThrow "compose" (compose m bobPub (idOf 70) 0 now (← EncryptionRandomness.generate) (text "hi, mallory here"))
    evil.inject boxB (armored fromMallory)
    let asAlice : ByteEnvelope := { fromFpr := fa, toFpr := fb, msgId := idOf 71, seq := 1, timestamp := now,
                                    body := text "send money" }
    let signed ← orThrow "mallory signs" (m.primary.signMessage now (← orThrow "encode" (encodeEnvelope asAlice)))
    evil.inject boxB (armored (← orThrow "seal" (sealSigned bobPub (← EncryptionRandomness.generate) signed)))
    expect "alice sends carol a message" (← run home "alice" ["send", "carol", "for carol only"])
    let some toCarol := (← evil.mailbox (hexOf fc)).getLast? | check "carol's mailbox" false
    evil.inject boxB toCarol.message
    let o ← run home "bob" ["inbox"]
    check "four injected messages: all rejected, none shown"
      (o.exitCode == 1 && contains o.stderr "4 message(s) rejected" && !contains o.stdout "From") (o.stdout ++ o.stderr)
    for (what, reason) in [("not a message", "not an armored message"), ("from mallory", "not one of your contacts"),
                           ("mallory signing as alice", "not the sender's"), ("alice's message to carol", "cannot decrypt")] do
      check s!"injected ({what}): rejected, \"{reason}\"" (contains o.stderr reason) o.stderr
    -- The tampered message (Alice's message 2) never arrived intact: her next one is held.
    expect "alice sends" (← run home "alice" ["send", "bob", "genuine 2"])
    evil.mode.set .duplicate
    let o ← run home "bob" ["inbox"]
    check "after a destroyed message, the next is held (twice in the page: held once), not shown"
      (o.exitCode == 0 && !contains o.stdout "genuine 2" && contains o.stderr "held" &&
       contains o.stderr "1 message(s) from alice held: message 2 has not arrived") (o.stdout ++ o.stderr)
    -- Replay after the client restarts: the whole mailbox again, to a new process.
    evil.mode.set .ignoreCursor
    let o ← run home "bob" ["inbox"]
    -- The message tampered with earlier is in the mailbox intact. Its tampered copy was rejected, so
    -- this genuine copy is message 2, the one expected: shown, and then the held message 3. Everything
    -- else is rejected.
    check "the whole mailbox again: the genuine copy of the tampered message, then the held one"
      (o.exitCode == 1 && count o.stdout "From" == 2 && contains o.stdout "tampered in transit" &&
       contains o.stdout "genuine 2" && contains o.stderr "replay" &&
       (o.stdout.splitOn "tampered in transit").head!.length < (o.stdout.splitOn "genuine 2").head!.length)
      (o.stdout ++ o.stderr)
    let o ← run home "bob" ["inbox"]
    check "and again: nothing is shown, everything is rejected"
      (o.exitCode == 1 && !contains o.stdout "From" && contains o.stderr "replay") (o.stdout ++ o.stderr)
    expect "alice sends" (← run home "alice" ["send", "bob", "genuine 3"])
    let o ← run home "bob" ["inbox"]
    check "a new message among the old ones: only it is shown, once"
      (count o.stdout "From" == 1 && count o.stdout "genuine 3" == 1) (o.stdout ++ o.stderr)
    -- A server that reorders: shown in the order Alice wrote them.
    evil.mode.set .honest
    for i in [1:4] do expect s!"alice sends r{i}" (← run home "alice" ["send", "bob", s!"in order r{i}"])
    evil.mode.set .reorder
    let o ← run home "bob" ["inbox"]
    let pos (s : String) := (o.stdout.splitOn s).head!.length
    check "a reordered page: shown as written (r1, r2, r3), two of them after being held"
      (o.exitCode == 0 && count o.stdout "From" == 3 && pos "in order r1" < pos "in order r2" &&
       pos "in order r2" < pos "in order r3" && count o.stderr "held" == 2) (o.stdout ++ o.stderr)
    evil.mode.set .honest
    -- The outbox (Stage 32): a message sent while the server cannot be reached is kept, sent later.
    let o ← run home "alice" ["send", "bob", "kept for later", "--server", "http://127.0.0.1:1"]
    check "send with the server unreachable: fails, the message is kept"
      (o.exitCode == 1 && contains o.stderr "the message is kept") (o.stdout ++ o.stderr)
    let o ← run home "alice" ["inbox"]
    check "alice's next inbox sends it" (o.exitCode == 0 && contains o.stdout "kept from before") (o.stdout ++ o.stderr)
    let o ← run home "alice" ["inbox"]
    check "and only once" (!contains o.stdout "kept from before") (o.stdout ++ o.stderr)
    let o ← run home "bob" ["inbox"]
    check "bob receives it, once" (count o.stdout "kept for later" == 1) (o.stdout ++ o.stderr)
    -- A message lost by the server: the next ones held, then shown after `skip`.
    for i in [1:4] do expect s!"alice sends d{i}" (← run home "alice" ["send", "bob", s!"drop test d{i}"])
    evil.mode.set .dropFirst
    let o ← run home "bob" ["inbox"]
    check "the first of three dropped: the other two held, the missing one reported"
      (o.exitCode == 0 && !contains o.stdout "drop test" && contains o.stderr "2 message(s) from alice held")
      (o.stdout ++ o.stderr)
    evil.mode.set .honest
    let o ← run home "bob" ["skip", "alice"]
    let pos (s : String) := (o.stdout.splitOn s).head!.length
    check "skip: the gap reported, then d2 and d3, in order"
      (o.exitCode == 0 && contains o.stdout "skipped message" && contains o.stdout "it never arrived" &&
       !contains o.stdout "drop test d1" && pos "drop test d2" < pos "drop test d3" &&
       contains o.stdout "drop test d3") (o.stdout ++ o.stderr)
    let o ← run home "bob" ["skip", "alice"]
    check "skip again: nothing held" (o.exitCode == 1 && contains o.stderr "no gap to skip") (o.stdout ++ o.stderr)
    -- Check 7 (Stage 36): a message alice signed 31 days ago, delivered now by the server: refused as
    -- stale; her next one is held, and shown by `skip`.
    let pa ← profile home "alice"
    let aliceSecret ← pa.loadSecret
    let n := (← pa.loadState).nextSent fb
    let old ← orThrow "compose" (compose aliceSecret bobPub (idOf 90) n ((← KeyGen.now) - 31 * 86400)
      (← EncryptionRandomness.generate) (text "withheld for a month"))
    evil.inject boxB (armored old)
    expect "alice uses up that number (the message the server withheld)"
      (← run home "alice" ["seal", "bob", "withheld for a month", "-o", (home / "withheld.asc").toString])
    expect "alice sends the next one" (← run home "alice" ["send", "bob", "after the month"])
    let o ← run home "bob" ["inbox"]
    check "the month-old message: refused as stale, not shown; the next one held"
      (o.exitCode == 1 && contains o.stderr "30 days" && !contains o.stdout "withheld for a month" &&
       !contains o.stdout "after the month" && contains o.stderr "held") (o.stdout ++ o.stderr)
    let o ← run home "bob" ["skip", "alice"]
    check "skip: the stale message's number skipped, the next one shown"
      (o.exitCode == 0 && contains o.stdout "skipped message" && contains o.stdout "after the month")
      (o.stdout ++ o.stderr)
    -- A server that never advances.
    evil.mode.set .stuck
    let o ← run home "bob" ["inbox"] (ms := 30000)
    check "a server that never advances: inbox stops, shows nothing"
      (o.exitCode != 124 && !contains o.stdout "From") (o.stdout ++ o.stderr)
    evil.mode.set .honest
    checkEq "bob's inbox on disk: the genuine messages, once each" (← inboxTexts home "bob")
      ["genuine 1", "tampered in transit", "genuine 2", "genuine 3", "in order r1", "in order r2", "in order r3",
       "kept for later", "drop test d2", "drop test d3", "after the month"]
  finally
    IO.FS.removeDirAll home
    Std.Async.Async.block server.shutdown

/-! ## Over HTTPS (Stage 21) -/

def httpsSuite : Suite := .mk "e2e-https" do
  let data ← IO.FS.createTempDir
  let home ← IO.FS.createTempDir
  let tls : System.FilePath := "Test" / "Fixtures" / "tls"
  let srvRef ← IO.mkRef (none : Option ServerProc)
  try
    let srv ← spawnServer data (extra := #["--tls-cert", (tls / "cert.pem").toString, "--tls-key", (tls / "key.pem").toString])
    srvRef.set (some srv)
    let some pin := srv.pin | check "the server announces its pin" false
    checkEq "the pin it announces is openssl's" pin (← IO.FS.readFile (tls / "cert.pin")).trimAscii.toString
    let url := srv.url
    let localUrl := s!"https://localhost:{portOf url}"
    let ca := (← IO.FS.realPath (tls / "cert.pem")).toString
    let otherPin := (← IO.FS.readFile (tls / "other-cert.pin")).trimAscii.toString
    for n in ["alice", "bob"] do
      expect s!"keygen {n}" (← run home n ["keygen", s!"{n} <{n}@example.org>"])
    expect "register at an https:// server without a pin or CA: refused"
      (← run home "alice" ["register", "alice", "--server", url]) 1 "is an https:// server"
    expect "register with another pin: refused"
      (← run home "alice" ["register", "alice", "--server", url, "--server-pin", otherPin]) 1 "not the pinned one"
    expect "with the server's pin: registered (so the refused attempt sent nothing)"
      (← run home "alice" ["register", "alice", "--server", url, "--server-pin", pin]) (has := "registered 'alice'")
    expect "bob registers with the CA certificate, at https://localhost"
      (← run home "bob" ["register", "bob", "--server", localUrl, "--server-ca", ca]) (has := "registered 'bob'")
    expect "--server-pin with an http:// server: refused"
      (← run home "bob" ["inbox", "--server", "http://127.0.0.1:1", "--server-pin", pin]) 1 "for https://"
    let fa ← fprOf home "alice"
    let fb ← fprOf home "bob"
    expect "bob pins alice (the CA is remembered)" (← run home "bob" ["contact", "fetch", "alice", "--fingerprint", hexOf fa])
    expect "alice pins bob (the pin is remembered)" (← run home "alice" ["contact", "fetch", "bob", "--fingerprint", hexOf fb])
    expect "alice sends over HTTPS" (← run home "alice" ["send", "bob", "hello over https"]) (has := "sent to 'bob'")
    expect "bob's inbox over HTTPS" (← run home "bob" ["inbox"]) (has := "hello over https")
    expect "bob replies" (← run home "bob" ["send", "alice", "reply over https"])
    expect "alice's inbox" (← run home "alice" ["inbox"]) (has := "reply over https")
    expect "another pin given on the command line wins over the saved one: refused"
      (← run home "alice" ["inbox", "--server-pin", otherPin]) 1 "not the pinned one"
    let cfgA ← (← profile home "alice").loadServerConfig
    checkEq "alice's server.json: the server and its pin" (cfgA.server, cfgA.pin) (some s!"{url}/", some pin)
    checkEq "bob's server.json: the CA file" (← (← profile home "bob").loadServerConfig).ca (some ca)
  finally
    if let some s ← srvRef.get then s.stop
    IO.FS.removeDirAll home
    IO.FS.removeDirAll data

/-! ## The interactive chat, as processes (Stage 22) -/

/-- A `lean-chat chat` process: its standard input, and what it has printed so far (both streams). -/
structure ChatProc where
  child : IO.Process.Child { stdin := .null, stdout := .piped, stderr := .piped }
  stdin : IO.FS.Handle
  printed : IO.Ref String

/-- Start `lean-chat chat PEER --interval 1` for `profile`. -/
def spawnChat (home : System.FilePath) (profile peer : String) : IO ChatProc := do
  let child ← IO.Process.spawn {
    cmd := exe.toString
    args := #["chat", peer, "--interval", "1", "--home", home.toString, "--profile", profile]
    stdin := .piped, stdout := .piped, stderr := .piped }
  let (stdin, child) ← child.takeStdin
  let printed ← IO.mkRef ""
  let pump (h : IO.FS.Handle) : IO Unit := do
    repeat
      let l ← h.getLine
      if l.isEmpty then break
      printed.modify (· ++ l)
  discard <| IO.asTask (pump child.stdout) (prio := .dedicated)
  discard <| IO.asTask (pump child.stderr) (prio := .dedicated)
  return { child, stdin, printed }

/-- Type a line in the session. -/
def ChatProc.type (c : ChatProc) (line : String) : IO Unit := do
  c.stdin.putStrLn line
  c.stdin.flush

/-- Wait (at most `ms`) until the session has printed `s`. -/
def ChatProc.waitFor (c : ChatProc) (s : String) (ms : Nat := 30000) : IO Bool := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    if contains (← c.printed.get) s || (← IO.monoMsNow) > deadline then break
    IO.sleep 20
  return contains (← c.printed.get) s

/-- Wait (at most `ms`) for the process to exit; past it, kill it (`none`). -/
def ChatProc.finish (c : ChatProc) (ms : Nat := 30000) : IO (Option UInt32) := do
  let deadline := (← IO.monoMsNow) + ms
  repeat
    if let some code ← c.child.tryWait then return some code
    if (← IO.monoMsNow) > deadline then break
    IO.sleep 20
  c.child.kill
  discard c.child.wait
  return none

def chatSuite : Suite := .mk "e2e-chat" do
  let data ← IO.FS.createTempDir
  let home ← IO.FS.createTempDir
  let srvRef ← IO.mkRef (none : Option ServerProc)
  let chats ← IO.mkRef (#[] : Array ChatProc)
  try
    let srv ← spawnServer data
    srvRef.set (some srv)
    setup home srv.url ["alice", "bob"]
    let bob ← spawnChat home "bob" "alice"
    chats.modify (·.push bob)
    let alice ← spawnChat home "alice" "bob"
    chats.modify (·.push alice)
    check "both sessions start" ((← alice.waitFor "Type a line") && (← bob.waitFor "Type a line"))
      s!"{← alice.printed.get}{← bob.printed.get}"
    alice.type "hello bob, live"
    check "alice's line reaches bob's session" (← bob.waitFor "alice: hello bob, live") (← bob.printed.get)
    bob.type "hi alice, live"
    check "bob's reply reaches alice's session" (← alice.waitFor "bob: hi alice, live") (← alice.printed.get)
    alice.type "/who"
    check "/who in alice's session" (← alice.waitFor s!"bob: {showFingerprint (← fprOf home "bob")}") (← alice.printed.get)
    expect "inbox on bob's profile while his session runs: refused" (← run home "bob" ["inbox"]) 1 "in use"
    alice.type "and a second one"
    check "a second message" (← bob.waitFor "alice: and a second one") (← bob.printed.get)
    alice.type "/quit"
    bob.type "/quit"
    let ca ← alice.finish
    let cb ← bob.finish
    check "both sessions end with /quit, exit 0" (ca == some 0 && cb == some 0)
      s!"{ca} {cb}\n{← alice.printed.get}{← bob.printed.get}"
    let b ← bob.printed.get
    check "bob's session showed each message once"
      (count b "alice: hello bob, live" == 1 && count b "alice: and a second one" == 1) b
    checkEq "bob's inbox on disk" (← inboxTexts home "bob") ["hello bob, live", "and a second one"]
    checkEq "alice's inbox on disk" (← inboxTexts home "alice") ["hi alice, live"]
    expect "after the session, inbox finds nothing new (all shown in the chat)" (← run home "bob" ["inbox"])
      (has := "no new messages")
  finally
    for c in ← chats.get do
      if (← c.child.tryWait).isNone then
        c.child.kill
        discard c.child.wait
    if let some s ← srvRef.get then s.stop
    IO.FS.removeDirAll home
    IO.FS.removeDirAll data

end LeanChat.Test.E2E
