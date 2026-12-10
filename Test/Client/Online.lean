import LeanChat.Client.Online
import LeanChat.Server.Http
import Test.Framework
import Test.Util
import Test.Client.Offline
import Test.Server.Api

/-!
Online chat (Stage 18).

* `online-chat`: the commands, in process, against the Stage 16 server running in this process, in a
  temporary home: `register` (remembering the server; a name taken by another key), `contact fetch`
  (no fingerprint: nothing pinned; a wrong one: refused; the right one; confirming at a terminal with
  `yes`, or not), `send`, `inbox` (shown once, then "no new messages"). The server re-delivering a
  message: rejected as a replay, not shown. A message from someone who is not a contact: rejected.
  Losing the cursor: everything comes again and is rejected, nothing shown twice. Paging. A server
  that is down.
* `online-process`: the Stage 18 demo with separate processes: `lean-chat-server serve`, and two
  `lean-chat` profiles that register, pin each other and exchange messages.
-/

namespace LeanChat.Test.Client.Online
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol.Concrete LeanChat.Client
open LeanChat.Test.Unit.KeyGen (contains)
open LeanChat.Test.Client.Offline (capture exe)
open LeanChat.Test.Server.Api (serverExe)

/-- Standard input for a command: `input`, as a terminal if `tty`. -/
def stdinOf (input : String) (tty : Bool) : IO IO.FS.Stream := do
  let r ← IO.mkRef ({ data := input.toUTF8 } : IO.FS.Stream.Buffer)
  let s := IO.FS.Stream.ofBuffer r
  return { s with isTty := pure tty }

/-- Run a client command in `home` with `profile`; standard input is `input` (not a terminal unless
    `tty`). -/
def lc (home : System.FilePath) (profile : String) (cmd : List String → IO UInt32) (args : List String)
    (input : String := "") (tty : Bool := false) : IO (UInt32 × String × String) := do
  let stdin ← stdinOf input tty
  capture (IO.withStdin stdin (cmd (args ++ ["--home", home.toString, "--profile", profile])))

/-- `a` occurs in `s`, before the first `b`. -/
def before (s a b : String) : Bool := ((s.splitOn a).head!).length < ((s.splitOn b).head!).length

def fprOf (home : System.FilePath) (profile : String) : IO (List UInt8) := do
  let p ← Profile.resolve (some home.toString) (some profile)
  return fingerprint (← p.loadSecret).pub

def onlineSuite : Suite := .mk "online-chat" do
  let (server, addr) ← Std.Async.Async.block (LeanChat.Server.start { port := 0, log := false })
  let port := match addr with
    | .v4 a => a.port
    | .v6 a => a.port
  let url := s!"http://127.0.0.1:{port}"
  let home ← IO.FS.createTempDir
  try
    for (p, uid) in [("alice", "Alice <alice@example.org>"), ("bob", "Bob <bob@example.org>"),
                     ("carol", "Carol <carol@example.org>")] do
      let (c, _, err) ← lc home p Commands.keygen [uid]
      unless c == 0 do check s!"keygen {p}" false err
    let fa ← fprOf home "alice"
    let fb ← fprOf home "bob"
    let fc ← fprOf home "carol"
    -- register
    let (c, _, err) ← lc home "alice" Commands.«register» ["alice"]
    check "register without a server: refused" (c == 1 && contains err "no server") err
    let (c, out, err) ← lc home "alice" Commands.«register» ["alice", "--server", url]
    check "register alice: exit 0, shows her fingerprint" (c == 0 && contains out (showFingerprint fa)) (out ++ err)
    let (c, out, err) ← lc home "alice" Commands.«register» ["alice"]
    check "register again (the server remembered): already registered" (c == 0 && contains out "already registered") (out ++ err)
    let (c, _, err) ← lc home "carol" Commands.«register» ["alice", "--server", url]
    check "register a name taken by another key: refused" (c == 1 && contains err "taken") err
    let (c, _, err) ← lc home "carol" Commands.«register» ["../x", "--server", url]
    check "register an invalid name: refused" (c == 1 && contains err "invalid name") err
    for p in ["bob", "carol"] do
      let (c, _, err) ← lc home p Commands.«register» [p, "--server", url]
      unless c == 0 do check s!"register {p}" false err
    let p ← Profile.resolve (some home.toString) (some "alice")
    let cfg ← p.loadServerConfig
    checkEq "server.json: the server and the name" (cfg.server, cfg.name) (some s!"{url}/", some "alice")
    -- contact fetch
    let contactsOf (who : String) : IO (List String) := do
      return (← (← Profile.resolve (some home.toString) (some who)).loadContacts).map (·.name)
    let (c, _, err) ← lc home "bob" Commands.contactWithFetch ["fetch", "alice"]
    check "contact fetch without --fingerprint: shows the key, pins nothing"
      (c == 1 && contains err (showFingerprint fa) && contains err "Nothing pinned") err
    check "it does not suggest the server's fingerprint as the one to type" (!contains err s!"--fingerprint '{showFingerprint fa}'") err
    checkEq "bob's contacts: still none" (← contactsOf "bob") []
    let (c, _, err) ← lc home "bob" Commands.contactWithFetch ["fetch", "alice", "--fingerprint", showFingerprint fc]
    check "contact fetch with a wrong fingerprint: refused" (c == 1 && contains err "does not have the fingerprint") err
    checkEq "bob's contacts: still none" (← contactsOf "bob") []
    let (c, out, err) ← lc home "bob" Commands.contactWithFetch ["fetch", "alice", "--fingerprint", hexOf fa]
    check "contact fetch with the right fingerprint: pinned" (c == 0 && contains out "added contact 'alice'") (out ++ err)
    let (c, out, err) ← lc home "bob" Commands.contactWithFetch ["fetch", "alice", "--fingerprint", hexOf fa]
    check "fetching a contact again: looks for updates, finds none" (c == 0 && contains out "up to date") (out ++ err)
    let (c, _, err) ← lc home "alice" Commands.contactWithFetch ["fetch", "bob"] (input := "no\n") (tty := true)
    check "at a terminal, answering no: nothing pinned"
      (c == 1 && contains err "type its last group" && contains err "Nothing pinned") err
    -- D25 (Stage 46): the user IDs, quoted, come before the fingerprint, which is the last thing shown
    -- before the question.
    check "at a terminal: the user ID quoted, before the fingerprint, which comes last"
      (contains err "user ID: \"Bob <bob@example.org>\"" && before err "user ID:" (showFingerprint fb) &&
        before err (showFingerprint fb) "If this is exactly") err
    let (c, _, err) ← lc home "alice" Commands.contactWithFetch ["fetch", "bob"] (input := "yes\n") (tty := true)
    check "at a terminal, answering yes: not enough, nothing pinned" (c == 1 && contains err "Nothing pinned") err
    checkEq "alice's contacts: still none" (← contactsOf "alice") []
    let (c, out, err) ← lc home "alice" Commands.contactWithFetch ["fetch", "bob"]
      (input := s!"{(Commands.lastGroup fb).toLower}\n") (tty := true)
    check "at a terminal, typing the fingerprint's last group: pinned" (c == 0 && contains out "added contact 'bob'") (out ++ err)
    let (c, _, err) ← lc home "carol" Commands.contactWithFetch ["fetch", "nobody"]
    check "contact fetch of an unknown name" (c == 1 && contains err "knows no user") err
    let (c, _, err) ← lc home "carol" Commands.contactWithFetch ["fetch", "bob", "--fingerprint", hexOf fb]
    check "carol pins bob" (c == 0) err
    let (c, out, _) ← lc home "bob" Commands.contactWithFetch ["list"]
    check "the offline subcommands still work (contact list)" (c == 0 && contains out "alice") out
    -- send and inbox
    let (c, out, err) ← lc home "alice" Commands.send ["bob", "hello", "Bob"]
    check "send (alice to bob)" (c == 0 && contains out "sent to 'bob'") (out ++ err)
    let (c, out, err) ← lc home "alice" Commands.send ["bob"] (input := "from stdin\n")
    check "send, the text from standard input" (c == 0) (out ++ err)
    let (c, _, err) ← lc home "alice" Commands.send ["carol", "x"]
    check "send to someone who is not a contact: refused" (c == 1 && contains err "no contact named") err
    -- What the server holds for bob, read with his key before his inbox empties it (Stage 49).
    let srv ← match Remote.Server.parse url with
      | .ok s => pure s
      | .error e => throw (IO.userError e)
    let bobKey ← (← Profile.resolve (some home.toString) (some "bob")).loadSecret
    let held ← Remote.fetch srv bobKey
    checkEq "bob's mailbox on the server: alice's two messages" held.messages.length 2
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "inbox (bob): both messages, from alice, in order"
      (c == 0 && contains out "From alice" && contains out "hello Bob" && contains out "from stdin" &&
       before out "hello Bob" "from stdin")
      (out ++ err)
    let (c, out, _) ← lc home "bob" Commands.inbox []
    check "inbox again: no new messages" (c == 0 && contains out "no new messages") out
    let (c, out, _) ← lc home "alice" Commands.inbox []
    check "alice's inbox: empty" (c == 0 && contains out "no new messages") out
    checkEq "after bob's inbox, the server deleted what he saved (Stage 49)" (← Remote.fetch srv bobKey).messages.length 0
    -- The server delivers a message again.
    let some first := held.messages.head? | check "bob's mailbox" false
    discard <| Remote.post srv (hexOf fb) first.message
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "a message delivered again: rejected as a replay, not shown"
      (c == 1 && contains err "replay" && !contains out "hello Bob") (out ++ err)
    -- A message from carol, whom bob has not pinned.
    discard <| lc home "carol" Commands.send ["bob", "I am carol"]
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "a message from someone bob has not pinned: rejected, not shown"
      (c == 1 && contains err "not one of your contacts" && !contains out "I am carol") (out ++ err)
    -- Bob loses his cursor, and the server delivers everything again: nothing is shown twice.
    let pb ← Profile.resolve (some home.toString) (some "bob")
    pb.saveServerConfig { (← pb.loadServerConfig) with cursors := [] }
    for m in held.messages do discard <| Remote.post srv (hexOf fb) m.message
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "after losing the cursor: every message again rejected, none shown again"
      (c == 1 && !contains out "From alice" && contains err "2 message(s) rejected") (out ++ err)
    let st ← pb.loadState
    checkEq "bob's inbox on disk: the two messages, once each" (st.messages.map (·.env.text)) ["hello Bob", "from stdin"]
    -- Paging: five messages, two per page.
    for i in [1:6] do discard <| lc home "alice" Commands.send ["bob", s!"page message {i}"]
    let shown ← IO.mkRef ([] : List String)
    let r ← receiveNew pb srv (fun
      | .delivered _ d => shown.modify (· ++ [d.env.text])
      | _ => pure ()) (pageSize := 2)
    checkEq "paging (2 per page): all five, in order" (← shown.get) ((List.range 5).map (s!"page message {· + 1}"))
    checkEq "paging: delivered and rejected" r { delivered := 5, rejected := 0 }
    check "the cursor moved past the last message, and the server holds nothing more for bob"
      ((← pb.loadServerConfig).cursor s!"{url}/" (hexOf fb) > 0 && (← Remote.fetch srv bobKey).messages.isEmpty)
    -- A server that is down.
    let (c, _, err) ← lc home "bob" Commands.inbox ["--server", "http://127.0.0.1:1"]
    check "inbox with the server down: an error" (c == 1 && contains err "cannot connect") err
    let (c, _, err) ← lc home "bob" Commands.inbox ["extra"]
    check "inbox with an argument: usage error" (c == 2) err
  finally
    IO.FS.removeDirAll home
    Std.Async.Async.block server.shutdown

/-! ## As separate processes -/

def processSuite : Suite := .mk "online-process" do
  let child ← IO.Process.spawn { cmd := serverExe.toString, args := #["serve", "--port", "0", "--quiet"],
                                 stdout := .piped, stderr := .null, stdin := .null }
  let home ← IO.FS.createTempDir
  try
    let line ← child.stdout.getLine
    let url := (String.ofList (line.toList.filter (!·.isWhitespace))).replace "lean-chat-serverlisteningon" ""
    check "the server announces its URL" (url.startsWith "http://127.0.0.1:") line
    let run (profile : String) (args : List String) : IO IO.Process.Output :=
      IO.Process.output { cmd := exe.toString, args := (args ++ ["--home", home.toString, "--profile", profile]).toArray }
    let expect (what : String) (o : IO.Process.Output) (code : UInt32 := 0) (has : String := "") : TestM Unit :=
      check what (o.exitCode == code && (has.isEmpty || contains (o.stdout ++ o.stderr) has)) s!"exit {o.exitCode}: {o.stdout}{o.stderr}"
    expect "keygen alice" (← run "alice" ["keygen", "Alice <alice@example.org>"])
    expect "keygen bob" (← run "bob" ["keygen", "Bob <bob@example.org>"])
    expect "alice registers" (← run "alice" ["register", "alice", "--server", url]) (has := "registered 'alice'")
    expect "bob registers" (← run "bob" ["register", "bob", "--server", url]) (has := "registered 'bob'")
    let fa ← fprOf home "alice"
    let fb ← fprOf home "bob"
    expect "bob fetches alice, stdin not a terminal: nothing pinned" (← run "bob" ["contact", "fetch", "alice"]) 1 "Nothing pinned"
    expect "bob fetches alice with her fingerprint" (← run "bob" ["contact", "fetch", "alice", "--fingerprint", showFingerprint fa])
    expect "alice fetches bob with his fingerprint" (← run "alice" ["contact", "fetch", "bob", "--fingerprint", hexOf fb])
    expect "alice sends" (← run "alice" ["send", "bob", "hi", "from", "a", "process"]) (has := "sent to 'bob'")
    expect "bob's inbox shows it" (← run "bob" ["inbox"]) (has := "hi from a process")
    expect "bob replies" (← run "bob" ["send", "alice", "hello back"])
    expect "alice's inbox shows the reply" (← run "alice" ["inbox"]) (has := "hello back")
    expect "bob's inbox: nothing new" (← run "bob" ["inbox"]) (has := "no new messages")
  finally
    child.kill
    discard child.wait
    IO.FS.removeDirAll home

end LeanChat.Test.Client.Online
