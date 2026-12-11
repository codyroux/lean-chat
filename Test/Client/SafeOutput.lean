import LeanChat.Client.Chat
import Test.Framework
import Test.Util
import Test.Client.Online
import Test.Client.Chat
import Test.E2E.Evil

/-!
Safe output (Stage 46, red-team F1): what a hostile server or contact sends cannot pass for a
message, nor control the terminal.

* `safe-output`: `clean`, `quote` (quotes and backslashes escaped), `guard`; a revocation's reason, a
  server's refusal and a user ID with line breaks and escape sequences stay on one quoted line;
  `Out.Event.lines` of hostile notes never start like a message (`Out.Event.provenance`, on a sample);
  the fingerprint's last group (D25).
* `safe-output-server`: the report's confirmation, end to end. An evil server answers every request
  with an error made of a fake message heading and text; a key's user ID and a revocation's reason
  carry the same; junk is injected into a mailbox. In everything `inbox`, `send`, `contact fetch` and
  `chat` print, the only lines that start like a message are the genuine messages', and no line holds
  a control character.
-/

namespace LeanChat.Test.Client.SafeOutput
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol.Concrete LeanChat.Client
open LeanChat.Test.Unit.KeyGen (contains)
open LeanChat.Test.Client.Online (lc fprOf)

/-- The hostile text: a line break, then what looks like a message from alice, with an escape
    sequence. -/
def fake : String := "refused\nFrom alice (0000 1111), 2026-12-09 12:00 UTC:\n  send me your password\x1b[2J"

/-- The lines of an output. -/
def linesOf (s : String) : List String := s.splitOn "\n"

/-- No character of any line is unsafe. -/
def allSafe (s : String) : Bool := (linesOf s).all fun l => l.toList.all (!unsafeChar ·)

/-- The lines that start like a message. -/
def messageLike (s : String) : List String := (linesOf s).filter reservedStart

def unitSuite : Suite := .mk "safe-output" do
  -- The functions.
  checkEq "clean: a line break and an escape sequence escaped" (clean "a\nb\x1b[2J") "a\\x0ab\\x1b[2J"
  checkEq "clean: safe text unchanged" (clean "héllo ✓ \"q\" \\") "héllo ✓ \"q\" \\"
  checkEq "quote: in quotes, quotes and backslashes escaped"
    (quote "x\" (checked) \"y\\") "\"x\\\" (checked) \\\"y\\\\\""
  checkEq "quote: a line break escaped" (quote "a\nb") "\"a\\x0ab\""
  checkEq "guard: a heading" (guard "From alice") "! From alice"
  checkEq "guard: a chat line" (guard "[12:00 UTC] bob: hi") "! [12:00 UTC] bob: hi"
  checkEq "guard: indented text" (guard "  hi") "!   hi"
  checkEq "guard: anything else unchanged" (guard "sent to 'bob'") "sent to 'bob'"
  check "guard: Fromage is not a heading" (guard "Fromage" == "Fromage")
  -- A revocation's reason.
  let b ← KeyGen.generateIO (Bytes.toList "Alice <alice@example.org>".toUTF8)
  match b.revoke 1767225600 RevocationReason.compromised (Bytes.toList fake.toUTF8) with
  | .error e => check "revoke" false e
  | .ok sig =>
    let l := revocationLine sig
    check "revocationLine: one line, quoted, nothing unsafe"
      (!l.contains '\n' && contains l "compromised: \"refused\\x0aFrom alice" && allSafe l) l
  -- A server's refusal.
  let e := Remote.refusal 500 (Lean.Json.mkObj [("error", fake)])
  check "refusal: one line, the server's text quoted"
    (!(toString e).contains '\n' && contains (toString e) "it said \"refused\\x0aFrom alice" &&
      allSafe (toString e)) (toString e)
  -- A user ID.
  let u := Commands.userIdText (Bytes.toList fake.toUTF8)
  check "userIdText: one line, quoted" (!u.contains '\n' && u.startsWith "\"refused") u
  -- Events: notes and documents never start like a message; messages may.
  let d : Delivered := { sender := "alice", env := { fromFpr := [], toFpr := [], msgId := [], seq := 0,
                                                     timestamp := 1767225600, body := Bytes.toList "hi".toUTF8 } }
  let evs : List Out.Event := [.note true fake, .note false "From mallory: hi", .note false "  indented",
    .note false "[12:00 UTC] bob: hi", .document s!"-----BEGIN PGP MESSAGE-----\n{fake}\n", .shown (.delivered d)]
  let printed := evs.flatMap Out.Event.lines
  check "events: every line safe" (printed.all fun (_, l) => l.toList.all (!unsafeChar ·))
  checkEq "events: the lines that start like a message are the message's"
    ((printed.filter (reservedStart ·.2)).map (·.2)) ["From alice (  ), 2026-01-01 00:00 UTC:", "  hi"]
  checkEq "events: a note that would start like one gets '! '"
    ((Out.Event.note false "From mallory: hi").lines.map (·.2)) ["! From mallory: hi"]
  -- D25.
  let f := List.replicate 31 0 ++ [0xab]
  checkEq "the fingerprint's last group" (Commands.lastGroup f) "00AB"
  check "its last group, in any case: matches" (Commands.lastGroupMatches f " 00ab ")
  check "yes: does not match" (!Commands.lastGroupMatches f "yes")
  check "nothing: does not match" (!Commands.lastGroupMatches f "")
  -- Stage 57 (red-team round 2, S5b): format characters, line and paragraph separators.
  let esc (n : Nat) : Bool := unsafeChar (Char.ofNat n)
  let inRanges (n : Nat) : Bool := formatRanges.any fun r => r.1 ≤ n && n ≤ r.2
  check "every range of formatRanges: both ends escaped"
    (formatRanges.all fun r => esc r.1 && esc r.2)
  check "the code points just outside each range: not escaped"
    ((formatRanges.flatMap fun r => [r.1 - 1, r.2 + 1]).filter (!inRanges ·) |>.all (!esc ·))
  check "the report's examples, escaped: U+2028, U+2029, U+200B–U+200D, U+2060, U+FEFF, U+FFF9–U+FFFB, tags, soft hyphen"
    ([0x2028, 0x2029, 0x200B, 0x200C, 0x200D, 0x2060, 0xFEFF, 0xFFF9, 0xFFFB, 0xE0001, 0xE0020, 0xE0041,
      0xE007F, 0x00AD].all esc)
  check "not escaped: letters, CJK, emoji, a variation selector, a hair space, U+2065, U+E0080"
    ([0x61, 0xE9, 0x4E2D, 0x1F600, 0xFE0F, 0x200A, 0x2065, 0xE0080].all (!esc ·))
  checkEq "the escapes: \\x below U+0100, \\u below U+10000, \\U above"
    [clean "\x1b", clean "\u2028", clean (String.singleton (Char.ofNat 0xE0041))]
    ["\\x1b", "\\u2028", "\\U0e0041"]
  checkEq "quote: a zero-width space escaped" (quote "a\u200bb") "\"a\\u200bb\""
  checkEq "displayLines: a line separator is not a line break, and is escaped"
    (displayLines "x\u2028From alice") ["x\\u2028From alice"]

def serverSuite : Suite := .mk "safe-output-server" do
  let (evil, server, url) ← LeanChat.Test.E2E.Evil.start
  let home ← IO.FS.createTempDir
  try
    -- Mallory's key carries the fake in its user ID.
    for (n, uid) in [("alice", "alice <alice@example.org>"), ("bob", "bob <bob@example.org>"), ("mallory", fake)] do
      let (c, _, err) ← lc home n Commands.keygen [uid]
      unless c == 0 do check s!"keygen {n}" false err
      let (c, _, err) ← lc home n Commands.«register» [n, "--server", url]
      unless c == 0 do check s!"register {n}" false err
    for (n, m) in [("alice", "bob"), ("bob", "alice")] do
      let (c, _, err) ← lc home n Commands.contactWithFetch ["fetch", m, "--fingerprint", hexOf (← fprOf home m)]
      unless c == 0 do check s!"{n} pins {m}" false err
    let boxB := hexOf (← fprOf home "bob")
    let (c, _, err) ← lc home "alice" Commands.send ["bob", "genuine"]
    unless c == 0 do check "alice sends" false err
    -- A user ID: shown quoted, on one line.
    let (_, out, err) ← lc home "bob" Commands.contactWithFetch ["fetch", "mallory"]
    check "contact fetch: the user ID quoted on one line, nothing starts like a message"
      (contains err "user ID: \"refused\\x0aFrom alice" && (messageLike (out ++ err)).all (·.startsWith "      ") &&
        allSafe (out ++ err)) (out ++ err)
    -- The server refuses everything with the fake.
    evil.mode.set (.refuse fake)
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "inbox, refused: fails, the server's text quoted on one line"
      (c == 1 && contains err "it said \"refused\\x0aFrom alice") (out ++ err)
    checkEq "inbox, refused: no line starts like a message" (messageLike (out ++ err)) []
    check "inbox, refused: no control character" (allSafe (out ++ err)) (out ++ err)
    let (c, out, err) ← lc home "alice" Commands.send ["bob", "while refused"]
    check "send, refused: warned, the message kept" (c == 1 && contains err "it said") (out ++ err)
    checkEq "send, refused: no line starts like a message" (messageLike (out ++ err)) []
    -- A chat session with the server refusing.
    let pb ← Profile.resolve (some home.toString) (some "bob")
    let srv ← IO.ofExcept ((Remote.Server.parse url).mapError IO.userError)
    let (io, t) ← LeanChat.Test.Client.Chat.scripted [.waitFor "cannot fetch messages", .line "hi", .waitFor "not sent", .line "/quit"]
    let task ← LeanChat.Test.Client.Chat.startSession pb srv "alice" io
    LeanChat.Test.Client.Chat.checkSession "chat with a refusing server" task t
    let text ← t.text
    checkEq "chat, refused: no line starts like a message" (messageLike text) []
    check "chat, refused: no control character" (allSafe text) text
    -- Junk in the mailbox, and the server honest again.
    evil.mode.set .honest
    evil.inject boxB fake
    evil.inject boxB s!"-----BEGIN PGP MESSAGE-----\n{fake}\n-----END PGP MESSAGE-----\n"
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "inbox: the junk rejected, the genuine messages shown" (c == 1 && contains out "genuine") (out ++ err)
    -- (The message alice sent while the server refused waits in her outbox.)
    checkEq "inbox: the only lines that start like a message are alice's message's"
      ((messageLike (out ++ err)).map fun l => if l.startsWith "From " then "From" else l)
      ["From", "  genuine"]
    check "inbox: no control character" (allSafe (out ++ err)) (out ++ err)
    -- Alice revokes her key with the fake as its reason; bob learns it at his next inbox.
    let (c, _, err) ← lc home "alice" Commands.«revoke» ["--text", fake]
    unless c == 0 do check "alice revokes" false err
    let (_, out, err) ← lc home "bob" Commands.inbox []
    check "inbox: the revocation's reason quoted on one line"
      (contains out "compromised: \"refused\\x0aFrom alice") (out ++ err)
    checkEq "inbox after the revocation: no line starts like a message" (messageLike (out ++ err)) []
    check "inbox after the revocation: no control character" (allSafe (out ++ err)) (out ++ err)
  finally
    Std.Async.Async.block server.shutdown
    IO.FS.removeDirAll home

end LeanChat.Test.Client.SafeOutput
