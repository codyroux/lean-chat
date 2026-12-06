import LeanChat.Client.Online

/-!
# `lean-chat chat NAME`: an interactive session (Stage 22)

```
lean-chat chat NAME [--server URL] [--interval SECONDS]
```

A session with the contact `NAME`, through the profile's server (the one `register` saved, or
`--server`, `--server-pin`, `--server-ca` as for the other online commands). Two things happen at
once:
* the session reads lines typed by the user; each line is signed, encrypted to `NAME` and posted
  (`Commands.sealTo`, `Remote.post`), and shown as `[HH:MM UTC] you: …` once the server took it, or
  `! not sent: …`;
* a polling task fetches the mailbox every `--interval` seconds (default 2) with `receiveHeld`, so
  every message goes through `Client.receiveOne` (checks 1–6; early messages held, then released in
  order), and is saved before it is shown, exactly as with `inbox`.

What is shown:
* a message that passed every check: `[HH:MM UTC] NAME: text` (the time the sender signed). A
  message from another contact is shown too, as `carol (not in this chat)`, since it is now read;
* a rejected message: `! message ID from the server rejected, not shown: REASON`, on standard error;
* the server being unreachable, once, and again when it is back.
Message text goes through `displayLines` (`Client.Display`): no control characters, and every line
of a message after the first is indented, so a contact cannot forge a line of the session.

Lines beginning with `/` are commands: `/help`, `/who` (the two fingerprints), `/skip` (show the
contact's held messages, accepting that the missing ones are lost, D10), `/quit` (also `/exit`, or
the end of input). `//TEXT` sends `/TEXT`.

Sending goes through the outbox (D11): a line is composed and saved, with its number, before it is
posted, and what the outbox holds from before is posted first (also when the session starts). A line
the server cannot be reached for stays in the outbox.

**The profile lock is held for the whole session.** Only the input side writes `sent.json`; the
polling task and `/skip` write the inbox, one at a time (a mutex). `inbox` or a second `chat` on the
same profile is refused while the session runs. Leaving stops the polling task and waits for it to finish
its current fetch (saving included) before the lock is released.

The session reads and writes through `ChatIO`, so the tests drive it in process.
-/

namespace LeanChat.Client

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-! ## Input lines -/

/-- What a line typed in a session asks for. -/
inductive ChatInput where
  | send (text : String)
  | quit
  | help
  | who
  /-- `/skip`: accept the gap before the contact's held messages. -/
  | skipGap
  /-- An empty (or blank) line: nothing. -/
  | skip
  | unknown (command : String)
  deriving Repr, DecidableEq

/-- A line without its line ending (LF, CRLF), as `getLine` returns it. -/
def dropLineEnd (l : List Char) : List Char :=
  match l.reverse with
  | '\n' :: rest => dropCR rest.reverse
  | _ => dropCR l

def parseChatLine (line : String) : ChatInput :=
  let l := dropLineEnd line.toList
  if l.all Char.isWhitespace then .skip
  else match l with
    | '/' :: '/' :: rest => .send (String.ofList ('/' :: rest))
    | '/' :: rest =>
      match (String.ofList rest).trimAscii.toString with
      | "quit" | "exit" | "q" => .quit
      | "help" | "?" => .help
      | "who" => .who
      | "skip" => .skipGap
      | cmd => .unknown cmd
    | _ => .send (String.ofList l)

/-! ## Output lines -/

/-- A message as lines: `head text` if the text is one line, else `head` and the text's lines,
    indented. -/
def messageLines (head text : String) : List String :=
  match displayLines text with
  | [l] => [s!"{head} {l}"]
  | ls => head :: ls.map ("    " ++ ·)

/-- A delivered message, in a session with `peer`, at time `now`. -/
def chatLines (peer : String) (now : Nat) (d : Delivered) : List String :=
  let who := if d.sender == peer then d.sender else s!"{d.sender} (not in this chat)"
  messageLines s!"[{Time.chatStamp now d.env.timestamp}] {who}:" d.env.text

def chatHelp : List String := [
  "Type a line and press Enter to send it.",
  "  /who     the lean-chat fingerprints in this chat",
  "  /skip    show the contact's held messages, accepting that the missing ones are lost",
  "  /quit    leave (also /exit, or end of input: Ctrl-D; on Windows Ctrl-Z then Enter)",
  "  /help    this help",
  "  //TEXT   send a line that begins with /",
  "Messages are shown only after every check passed: signed by the contact's pinned key,",
  "encrypted to you, in the order the contact wrote them. A message that fails is reported with '!'",
  "and not shown; one that arrives before an earlier one is held until that one arrives."]

/-! ## The session -/

/-- How a session reads lines and prints. `readLine` returns `none` at the end of input. `out` and
    `err` print one line each; the session never calls them from two tasks at once. -/
structure ChatIO where
  readLine : IO (Option String)
  out : String → IO Unit
  err : String → IO Unit

/-- Run `poll` every `intervalMs` until `stop` is set. A failure is reported (`onError`) when it is
    new, and the recovery once (`onRecover`). -/
def pollLoop (stop : IO.Ref Bool) (intervalMs : Nat) (poll : IO Unit) (onError : String → IO Unit)
    (onRecover : IO Unit) : IO Unit := do
  let mut failing : Option String := none
  while !(← stop.get) do
    match ← poll.toBaseIO with
    | .ok () =>
      if failing.isSome then onRecover
      failing := none
    | .error e =>
      let msg := toString e
      if failing != some msg then onError msg
      failing := some msg
    let wake := (← IO.monoMsNow) + intervalMs
    while !(← stop.get) && (← IO.monoMsNow) < wake do IO.sleep 20

/-- Seal `text` to `c` and post it through the outbox (`sendQueued`; the session holds the lock); its
    id on the server. -/
def sendLine (p : Profile) (srv : Remote.Server) (me : SecretKeyBlock) (c : Contact) (text : String)
    (report : Posted → IO Unit) : IO Nat := do
  Commands.checkKeys me c
  sendQueued p srv me c (Bytes.toList (Bytes.ofString text)) report

/-- A chat session with the contact `peer`, until `/quit` or the end of input. Holds the profile lock
    throughout. -/
def chatSession (p : Profile) (srv : Remote.Server) (peer : String) (io : ChatIO)
    (intervalMs : Nat := 2000) : IO Unit :=
  p.withLock do
    let me ← p.loadSecret
    Commands.checkOwnKey me
    let c ← Commands.findContact p peer
    let printing ← Std.Mutex.new ()
    let say (ls : List String) : IO Unit := printing.atomically do
      for l in ls do io.out l
    let warn (l : String) : IO Unit := printing.atomically (io.err l)
    say [s!"Chat with {peer} ({showFingerprint c.fingerprint}) through {srv.url}.",
         "Type a line and press Enter to send it; /help for commands, /quit to leave."]
    let posted : Posted → IO Unit
      | .sent o _ => say [s!"(message {o.seq + 1} to {o.name}, kept from before, sent)"]
      | .dropped o reason => warn s!"! message {o.seq + 1} to {o.name} dropped from the outbox: {reason}"
    let stateLock ← Std.Mutex.new ()
    try flushOutbox p srv posted
    catch e => warn s!"! messages kept from before not sent yet: {e}"
    let report : Fetched → IO Unit
      | .delivered _ d => do say (chatLines peer (← KeyGen.now) d)
      | .held _ sender expected got =>
        warn s!"! message {got + 1} from {sender} held: message {expected + 1} has not arrived yet"
      | .rejected id r => warn s!"! message {id} from the server rejected, not shown: {r}"
    let stop ← IO.mkRef false
    let secs := (intervalMs + 999) / 1000
    let poller ← IO.asTask (prio := .dedicated) <|
      pollLoop stop intervalMs (stateLock.atomically (discard (receiveHeld p srv report)))
        (fun e => warn s!"! cannot fetch messages: {e} (trying again every {secs} s)")
        (say ["(the server answers again)"])
    try
      repeat
        let some line ← io.readLine | break
        match parseChatLine line with
        | .skip => pure ()
        | .quit => break
        | .help => say chatHelp
        | .who =>
          say [s!"{peer}: {showFingerprint c.fingerprint}", s!"you: {showFingerprint (fingerprint me.pub)}"]
        | .unknown cmd =>
          warn s!"unknown command /{cmd}: /help lists the commands (start a line with // to send one that begins with /)"
        | .skipGap =>
          stateLock.atomically do
            match ← p.skipLocked me (← p.loadContacts) c.fingerprint with
            | some ((first, upto), released) =>
              say [Commands.skipLine peer first upto]
              let now ← KeyGen.now
              for d in released do say (chatLines peer now d)
            | none => warn s!"nothing from {peer} is held, so there is no gap to skip"
        | .send text =>
          match ← (sendLine p srv me c text posted).toBaseIO with
          | .ok _ =>
            let now ← KeyGen.now
            say (messageLines s!"[{Time.chatStamp now now}] you:" text)
          | .error e => warn s!"! not sent: {e}"
    finally
      stop.set true
      discard <| IO.wait poller
    say [s!"(left the chat with {peer})"]

namespace Commands

def chatUsage : String :=
  "usage: lean-chat chat NAME [--server URL] [--interval SECONDS]\n" ++
  "       an interactive session with the contact NAME (/help in it lists the commands);\n" ++
  "       new messages are fetched every SECONDS (default 2)"

def chat (args : List String) : IO UInt32 :=
  command "chat" chatUsage args fun o p => do
    let [name] := o.positional | usageError chatUsage
    let secs := (o.interval.map String.toNat?).getD (some 2)
    let some secs := secs.filter (fun n => 1 ≤ n && n ≤ 3600)
      | throw (IO.userError "--interval must be a whole number of seconds, 1 to 3600")
    let srv ← resolveServer o p
    let stdin ← IO.getStdin
    let stdout ← IO.getStdout
    let stderr ← IO.getStderr
    let io : ChatIO := {
      readLine := do
        let l ← stdin.getLine
        return if l.isEmpty then none else some l
      out := fun l => do
        stdout.putStrLn l
        stdout.flush
      err := fun l => do
        stderr.putStrLn l
        stderr.flush }
    chatSession p srv name io (secs * 1000)
    return 0

end Commands

end LeanChat.Client
