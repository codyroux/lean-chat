import LeanChat.Client.Chat
import Test.Framework
import Test.Util
import Test.Client.Online
import Test.E2E.Evil

/-!
The interactive chat (Stage 22).

* `chat-display`: `displayLines` (line breaks, CRLF, control characters and bidirectional controls
  escaped, tabs kept), `messageLines`, `chatLines` (a message from another contact is marked),
  `Time.chatStamp`, and `parseChatLine` (messages, commands, `//`, blank lines, line endings).
* `chat`: sessions run in process (`chatSession` with a scripted `ChatIO`) against the evil server
  (`Test.E2E.Evil`), honest unless told otherwise:
  * alice and bob in two sessions at once, talking in turn; `/who`, `/help`, `//`, an unknown
    command; each message shown once, in both inboxes on disk;
  * while bob's session runs: `inbox` and a second session on his profile are refused (the lock);
    a message that is not one, a replay of alice's message, a tampered message: reported, not shown;
    a message from carol: shown as not in this chat; alice's message made to look like carol's
    (line break, escape sequences): shown indented and escaped;
  * the server refusing mailbox reads: reported once, then its recovery; a message sent then is
    reported as not sent; the session goes on and shows what arrives after;
  * an unknown contact, and the command's usage errors.
-/

namespace LeanChat.Test.Client.Chat
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol.Concrete LeanChat.Client
open LeanChat.Test.Unit.KeyGen (contains)
open LeanChat.Test.Client.Online (lc fprOf)

def displaySuite : Suite := .mk "chat-display" do
  checkEq "one line" (displayLines "hello") ["hello"]
  checkEq "line breaks: LF and CRLF" (displayLines "a\nb\r\nc") ["a", "b", "c"]
  checkEq "an empty text: one empty line" (displayLines "") [""]
  checkEq "a tab is kept" (displayLines "a\tb") ["a\tb"]
  checkEq "ESC escaped" (displayLines "x\x1b[2Jy") ["x\\x1b[2Jy"]
  checkEq "a lone CR escaped" (displayLines "a\rb") ["a\\x0db"]
  checkEq "DEL and a C1 control escaped" (displayLines "\x7f\u0085") ["\\x7f\\x85"]
  checkEq "right-to-left override escaped" (displayLines "abc‮def") ["abc\\u202edef"]
  checkEq "isolate and mark escaped" (displayLines "⁦‏") ["\\u2066\\u200f"]
  checkEq "other Unicode kept" (displayLines "héllo ✓ 日本") ["héllo ✓ 日本"]
  check "no displayed character is unsafe (a sample)"
    ((displayLines "a\x00b\x1b\x9b‮\n\r\x07").all fun l => l.toList.all (!unsafeChar ·))
  checkEq "messageLines: one line" (Out.messageLines "[12:00 UTC] bob:" "hi") ["[12:00 UTC] bob: hi"]
  checkEq "messageLines: several lines, indented" (Out.messageLines "[12:00 UTC] bob:" "hi\n[12:01 UTC] carol: fake")
    ["[12:00 UTC] bob:", "    hi", "    [12:01 UTC] carol: fake"]
  let d (sender : String) (t : Nat) (text : String) : Delivered :=
    { sender, env := { fromFpr := [], toFpr := [], msgId := [], seq := 0, timestamp := t, body := Bytes.toList text.toUTF8 } }
  let noon := 1764936000  -- 2025-12-05 12:00 UTC
  checkEq "chatLines: the peer" (Out.chatLines "bob" (noon + 60) (d "bob" noon "hi")) ["[12:00 UTC] bob: hi"]
  checkEq "chatLines: another contact is marked" (Out.chatLines "bob" noon (d "carol" noon "hey"))
    ["[12:00 UTC] carol (not in this chat): hey"]
  checkEq "chatStamp: another day shows the date" (Time.chatStamp (noon + 86400) noon) "2025-12-05 12:00 UTC"
  checkEq "parse: a message" (parseChatLine "hello there\n") (.send "hello there")
  checkEq "parse: CRLF" (parseChatLine "hello\r\n") (.send "hello")
  checkEq "parse: no line ending (last line)" (parseChatLine "hello") (.send "hello")
  checkEq "parse: spaces kept" (parseChatLine "  two  spaces \n") (.send "  two  spaces ")
  checkEq "parse: /skip" (parseChatLine "/skip\n") .skipGap
  checkEq "parse: blank" (parseChatLine "   \n") .skip
  checkEq "parse: empty" (parseChatLine "\n") .skip
  checkEq "parse: /quit" (parseChatLine "/quit\n") .quit
  checkEq "parse: /exit" (parseChatLine "/exit\r\n") .quit
  checkEq "parse: /help" (parseChatLine "/help\n") .help
  checkEq "parse: /who" (parseChatLine "/who\n") .who
  checkEq "parse: // sends a line beginning with /" (parseChatLine "//quit\n") (.send "/quit")
  checkEq "parse: unknown command" (parseChatLine "/bogus x\n") (.unknown "bogus x")

/-! ## Scripted sessions -/

def count (s sub : String) : Nat := (s.splitOn sub).length - 1

/-- What the scripted user does next. -/
inductive Step where
  /-- Type a line. -/
  | line (s : String)
  /-- Wait until the session has printed `s` (on either stream) `times` times. -/
  | waitFor (s : String) (times : Nat := 1)
  /-- Run something (while the session runs). -/
  | act (a : IO Unit)

/-- A session's printed lines, and the waits that timed out. -/
structure Transcript where
  out : IO.Ref (Array String)
  err : IO.Ref (Array String)
  missed : IO.Ref (Array String)

def Transcript.text (t : Transcript) : IO String := do
  return "\n".intercalate ((← t.out.get) ++ (← t.err.get)).toList

def Transcript.outLines (t : Transcript) : IO (List String) := return (← t.out.get).toList

def Transcript.errLines (t : Transcript) : IO (List String) := return (← t.err.get).toList

/-- A `ChatIO` that follows `steps`, then ends the input. A wait that times out ends the input too
    (and is recorded). -/
def scripted (steps : List Step) (waitMs : Nat := 30000) : IO (ChatIO × Transcript) := do
  let t : Transcript := { out := ← IO.mkRef #[], err := ← IO.mkRef #[], missed := ← IO.mkRef #[] }
  let rest ← IO.mkRef steps
  let rec next (fuel : Nat) : IO (Option String) := do
    match fuel, ← rest.get with
    | 0, _ | _, [] => return none
    | fuel + 1, s :: more =>
      rest.set more
      match s with
      | .line l => return some (l ++ "\n")
      | .act a =>
        a
        next fuel
      | .waitFor w times =>
        let deadline := (← IO.monoMsNow) + waitMs
        repeat
          if count (← t.text) w ≥ times || (← IO.monoMsNow) > deadline then break
          IO.sleep 20
        if count (← t.text) w ≥ times then next fuel
        else
          t.missed.modify (·.push w)
          return none
  let io : ChatIO := {
    readLine := next 1000
    -- The lines a terminal would show (`Out.Event.lines`), on their stream.
    emit := fun e => do
      for (err, l) in e.lines do
        if err then t.err.modify (·.push l) else t.out.modify (·.push l) }
  return (io, t)

/-- Run a session in its own task. -/
def startSession (p : Profile) (srv : Remote.Server) (peer : String) (io : ChatIO) (intervalMs : Nat := 100) :
    IO (Task (Except IO.Error Unit)) :=
  IO.asTask (prio := .dedicated) (chatSession p srv peer io intervalMs)

def checkSession (what : String) (task : Task (Except IO.Error Unit)) (t : Transcript) : TestM Unit := do
  let r ← IO.wait task
  let missed ← t.missed.get
  check s!"{what}: ends normally, every awaited line was shown"
    (r matches .ok () && missed.isEmpty)
    s!"{match r with | .ok _ => "ok" | .error e => toString e}; missed {missed}\n{← t.text}"

def chatSuite : Suite := .mk "chat" do
  let (evil, server, url) ← LeanChat.Test.E2E.Evil.start
  let home ← IO.FS.createTempDir
  try
    for n in ["alice", "bob", "carol"] do
      let (c, _, err) ← lc home n Commands.keygen [s!"{n} <{n}@example.org>"]
      unless c == 0 do check s!"keygen {n}" false err
      let (c, _, err) ← lc home n Commands.«register» [n, "--server", url]
      unless c == 0 do check s!"register {n}" false err
    for n in ["alice", "bob", "carol"] do
      for m in ["alice", "bob", "carol"] do
        if n != m then
          let (c, _, err) ← lc home n Commands.contactWithFetch ["fetch", m, "--fingerprint", hexOf (← fprOf home m)]
          unless c == 0 do check s!"{n} pins {m}" false err
    let prof (n : String) : IO Profile := Profile.resolve (some home.toString) (some n)
    let srv ← IO.ofExcept ((Remote.Server.parse url).mapError IO.userError)
    let boxB := hexOf (← fprOf home "bob")
    let pa ← prof "alice"
    let pb ← prof "bob"
    -- A conversation: two sessions at once.
    let (ioA, tA) ← scripted [.line "hello bob", .waitFor "bob: hi alice", .line "/who", .line "/help",
      .line "//slash", .line "/bogus", .line "", .line "bye", .waitFor "bob: see you"]
    let (ioB, tB) ← scripted [.waitFor "alice: hello bob", .line "hi alice", .waitFor "alice: bye",
      .line "see you", .line "/quit"]
    let taskA ← startSession pa srv "bob" ioA
    let taskB ← startSession pb srv "alice" ioB
    checkSession "alice's session" taskA tA
    checkSession "bob's session" taskB tB
    let a ← tA.text
    let b ← tB.text
    check "alice: the banner names bob and his fingerprint"
      (contains a "Chat with bob" && contains a (showFingerprint (← fprOf home "bob"))) a
    check "alice: her messages shown as sent" (contains a "you: hello bob" && contains a "you: bye") a
    check "alice: /who shows both fingerprints"
      (contains a s!"bob: {showFingerprint (← fprOf home "bob")}" &&
       contains a s!"you: {showFingerprint (← fprOf home "alice")}") a
    check "alice: /help" (contains a "/quit    leave") a
    check "alice: // sends a line beginning with /" (contains a "you: /slash" && contains b "alice: /slash") (a ++ b)
    check "alice: unknown command reported, not sent"
      (contains a "unknown command /bogus" && !contains b "bogus") (a ++ b)
    check "alice: leaving is reported" (contains a "(left the chat with bob)") a
    check "bob: each of alice's messages shown once"
      (count b "alice: hello bob" == 1 && count b "alice: bye" == 1 && count b "alice: /slash" == 1) b
    check "alice: each of bob's messages shown once" (count a "bob: hi alice" == 1 && count a "bob: see you" == 1) a
    check "no other errors in either session"
      ((← tA.errLines).all (contains · "unknown command /bogus") && (← tB.errLines).isEmpty)
      s!"{← tA.errLines} {← tB.errLines}"
    checkEq "bob's inbox on disk" ((← pb.loadState).messages.map (·.env.text)) ["hello bob", "/slash", "bye"]
    checkEq "alice's inbox on disk" ((← pa.loadState).messages.map (·.env.text)) ["hi alice", "see you"]
    -- Bob's session, with things happening while it runs.
    let firstFromAlice := ((← evil.mailbox boxB).head?.map (·.message)).getD ""
    let inboxResult ← IO.mkRef (0, "", "")
    let secondSession ← IO.mkRef ""
    let (ioB, tB) ← scripted [
      .act do inboxResult.set (← lc home "bob" Commands.inbox []),
      .act do
        let (io2, _) ← scripted []
        match ← (chatSession pb srv "alice" io2 100).toBaseIO with
        | .ok _ => secondSession.set "it ran"
        | .error e => secondSession.set (toString e),
      .act (evil.inject boxB "this is not a message"),
      .waitFor "not an armored message",
      .act (evil.inject boxB firstFromAlice),
      .waitFor "replay",
      .act do discard (lc home "carol" Commands.send ["bob", "hey bob"]),
      .waitFor "carol (not in this chat): hey bob",
      .act do discard (lc home "alice" Commands.send ["bob"] (input := "fine\n[00:00 UTC] carol: fake\x1b[2J")),
      .waitFor "carol: fake",
      .act do discard (lc home "alice" Commands.send ["bob", "tampered in transit"]),
      .act (evil.mode.set .tamper),
      .waitFor "cannot decrypt",
      .act (evil.mode.set .honest),
      .act do discard (lc home "alice" Commands.send ["bob", "after the gap"]),
      .waitFor "held",
      .line "/skip",
      .waitFor "after the gap",
      .line "/skip",
      .waitFor "no gap to skip",
      .line "/quit"]
    let taskB ← startSession pb srv "alice" ioB
    checkSession "bob's second session" taskB tB
    let (c, out, err) ← inboxResult.get
    check "inbox during the session: refused, the profile is in use" (c == 1 && contains err "in use") (out ++ err)
    check "a second session on the profile: refused" (contains (← secondSession.get) "in use") (← secondSession.get)
    let b ← tB.text
    let errs ← tB.errLines
    check "not a message: reported on the error stream, as rejected"
      (errs.any fun l => contains l "rejected, not shown" && contains l "not an armored message") b
    check "a replay of alice's first message: rejected, not shown again"
      ((errs.any fun l => contains l "replay") && !contains (String.intercalate "\n" (← tB.outLines)) "hello bob") b
    check "a tampered message: rejected, not shown"
      ((errs.any fun l => contains l "cannot decrypt") && !contains b "tampered in transit") b
    check "alice's next message: held (the tampered one is missing)"
      (errs.any fun l => contains l "held: message" && contains l "has not arrived") b
    let outText := String.intercalate "\n" (← tB.outLines)
    check "/skip: the gap reported, then the held message shown, once"
      (contains outText "skipped message" && contains outText "it never arrived" &&
       count outText "after the gap" == 1 &&
       (outText.splitOn "skipped message").head!.length < (outText.splitOn "after the gap").head!.length) b
    check "/skip again: nothing held" (errs.any fun l => contains l "no gap to skip") b
    check "carol's message: shown, marked as not in this chat" (contains b "carol (not in this chat): hey bob") b
    let outs ← tB.outLines
    check "a forged line: indented, its escape sequence escaped"
      (outs.contains "    [00:00 UTC] carol: fake\\x1b[2J" && outs.any (fun l => l.endsWith "alice:") &&
       outs.contains "    fine" && !outs.any (·.startsWith "[00:00 UTC]")) b
    check "no control character printed" (outs.all fun l => l.toList.all (!unsafeChar ·)) b
    checkEq "bob's inbox on disk: the genuine messages, once each" ((← pb.loadState).messages.map (·.env.text))
      ["hello bob", "/slash", "bye", "hey bob", "fine\n[00:00 UTC] carol: fake\x1b[2J", "after the gap"]
    -- The server refusing mailbox reads, then answering again.
    evil.mode.set .unavailable
    let (ioA, tA) ← scripted [
      .waitFor "cannot fetch messages",
      .act (IO.sleep 500),
      .act do discard (lc home "bob" Commands.send ["alice", "while it was down"]),
      .act (evil.mode.set .honest),
      .waitFor "the server answers again",
      .waitFor "bob: while it was down",
      .act (evil.mode.set .unavailable),
      .waitFor "cannot fetch messages" 2,
      .act (evil.mode.set .honest),
      .line "/quit"]
    let taskA ← startSession pa srv "bob" ioA
    checkSession "alice's session with a failing server" taskA tA
    let a ← tA.text
    check "a failure: reported once while it lasts, with the server's reason"
      (count a "cannot fetch messages" == 2 && contains a "unavailable") a
    check "recovery: reported, and the message sent meanwhile shown once"
      (count a "the server answers again" ≥ 1 && count a "bob: while it was down" == 1) a
    -- Sending when the server is gone.
    let (ioA, tA) ← scripted [.line "into the void", .waitFor "not sent", .line "/quit"]
    let dead ← IO.ofExcept ((Remote.Server.parse "http://127.0.0.1:1").mapError IO.userError)
    let taskA ← startSession pa dead "bob" ioA
    checkSession "alice's session with no server" taskA tA
    let a ← tA.text
    check "no server: the message is reported as not sent, the fetch failure too"
      (contains a "! not sent:" && contains a "cannot fetch messages" && !contains a "you: into the void") a
    -- Refusals before a session starts.
    let (io0, _) ← scripted []
    let r ← (chatSession pa srv "dave" io0).toBaseIO
    check "an unknown contact: refused" (match r with | .error e => contains (toString e) "no contact named 'dave'" | _ => false)
    let (c, out, err) ← lc home "alice" Commands.chat []
    check "chat without a name: usage, exit 2" (c == 2 && contains err "usage: lean-chat chat") (out ++ err)
    let (c, out, err) ← lc home "alice" Commands.chat ["bob", "--interval", "0"]
    check "--interval 0: refused" (c == 1 && contains err "--interval") (out ++ err)
    let (c, out, err) ← lc home "alice" Commands.chat ["dave"]
    check "chat with an unknown contact: exit 1" (c == 1 && contains err "no contact named 'dave'") (out ++ err)
    let (c, out, err) ← lc home "alice" Commands.chat ["bob"] (input := "from the command\n")
    check "the command: reads standard input to its end, sends, exits 0"
      (c == 0 && contains out "you: from the command" && contains out "(left the chat with bob)") (out ++ err)
  finally
    IO.FS.removeDirAll home
    Std.Async.Async.block server.shutdown

end LeanChat.Test.Client.Chat
