import LeanChat.Client.Online
import LeanChat.Server.Http
import Test.Framework
import Test.Util
import Test.Client.Online
import Test.Server.Api

/-!
Mailbox access (Stage 49, red-team F4a and F4b; `docs/PLAN.md` D30), end to end against the server in
this process, with mailboxes of 3 messages.

`mailbox-access`: the report's reproductions, now failing for the attacker.
* **F4a.** Alice writes to Bob; Carol, any registered user, floods Bob's mailbox. The flood is
  refused once the mailbox is full (507); Alice's message is still there, and Bob's `inbox` shows it
  (Carol's junk rejected). Bob's `inbox` deleted what it saved, so posts are accepted again. When
  Bob's mailbox is full, Alice's `send` keeps her message in the outbox and says why; once Bob has
  read his mailbox, her next `inbox` sends it, and Bob gets it.
* **F4b.** An unsigned `GET` of Bob's mailbox is refused (401); ids are per mailbox, so Alice's box
  numbers from 1 whatever Bob's holds.
-/

namespace LeanChat.Test.Server.Access
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol.Concrete LeanChat.Client
open LeanChat.Test.Unit.KeyGen (contains)
open LeanChat.Test.Client.Online (lc fprOf)
open LeanChat.Test.Server.Api (armoredMessage)

def suite : Suite := .mk "mailbox-access" do
  let (server, addr) ← Std.Async.Async.block
    (LeanChat.Server.start { port := 0, log := false, limits := { maxMailbox := 3 } })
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
      let (c, _, err) ← lc home p Commands.«register» [p, "--server", url]
      unless c == 0 do check s!"register {p}" false err
    let fa ← fprOf home "alice"
    let fb ← fprOf home "bob"
    discard <| lc home "bob" Commands.contactWithFetch ["fetch", "alice", "--fingerprint", hexOf fa]
    discard <| lc home "alice" Commands.contactWithFetch ["fetch", "bob", "--fingerprint", hexOf fb]
    let srv ← match Remote.Server.parse url with
      | .ok s => pure s
      | .error e => throw (IO.userError e)
    let carol ← (← Profile.resolve (some home.toString) (some "carol")).loadSecret
    let bobPub := (← (← Profile.resolve (some home.toString) (some "bob")).loadSecret).pub
    let junk (i : Nat) : IO String := armoredMessage carol bobPub (200 + i) s!"junk {i}"
    -- F4a: the flood.
    let (c, _, err) ← lc home "alice" Commands.send ["bob", "genuine before the flood"]
    check "alice writes to bob" (c == 0) err
    let mut statuses := #[]
    for i in [0:3] do
      match ← Remote.tryPost srv (hexOf fb) (← junk i) with
      | .posted _ => statuses := statuses.push 201
      | .refused s _ => statuses := statuses.push s
    checkEq "F4a: carol floods bob's mailbox (3): two posts fit, the third is refused (507)"
      statuses.toList [201, 201, 507]
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "F4a: alice's message is not evicted: bob's inbox shows it, carol's junk rejected"
      (c == 1 && contains out "genuine before the flood" && contains err "2 message(s) rejected") (out ++ err)
    let r ← Remote.tryPost srv (hexOf fb) (← junk 3)
    check "bob's inbox deleted what it saved: posts are accepted again" (r matches .posted _)
    -- Bob's mailbox full again: alice's message waits in her outbox.
    for i in [4:6] do discard <| Remote.tryPost srv (hexOf fb) (← junk i)
    let (c, _, err) ← lc home "alice" Commands.send ["bob", "while your mailbox is full"]
    check "alice's send to a full mailbox: not sent yet, kept in the outbox, saying why"
      (c == 1 && contains err "507" && contains err "full" && contains err "kept") err
    let pa ← Profile.resolve (some home.toString) (some "alice")
    checkEq "alice's outbox holds it" ((← pa.loadState).outbox.length) 1
    let (c, _, _) ← lc home "alice" Commands.inbox []
    check "alice's inbox while bob's mailbox is still full: the message stays, the inbox works" (c == 0)
    checkEq "still in the outbox" ((← pa.loadState).outbox.length) 1
    discard <| lc home "bob" Commands.inbox []
    let (c, out, err) ← lc home "alice" Commands.inbox []
    check "once bob has read his mailbox, alice's next inbox sends it" (c == 0 && contains out "kept from before") (out ++ err)
    checkEq "alice's outbox is empty" ((← pa.loadState).outbox.length) 0
    let (_, out, err) ← lc home "bob" Commands.inbox []
    check "and bob gets it" (contains out "while your mailbox is full") (out ++ err)
    -- F4b: reading needs the mailbox key; ids are per mailbox.
    let (status, j) ← Net.requestJson srv.http "GET" (srv.url.resolve s!"/v1/mailbox/{hexOf fb}")
    check "F4b: an unsigned GET of bob's mailbox: 401, nothing read"
      (status == 401 && !(j.getObjVal? "messages" matches .ok _)) (toString status)
    let (c, _, err) ← lc home "bob" Commands.send ["alice", "hi alice"]
    check "bob writes to alice" (c == 0) err
    let page ← Remote.fetch srv (← pa.loadSecret)
    checkEq "F4b: ids are per mailbox: alice's first message is 1, whatever bob's box held"
      (page.messages.map (·.id)) [1]
    -- Stage 55 (D39): a server with --public-url accepts access only for that URL. Reached at
    -- another address, it refuses, naming its URL, so the operator sees what to add.
    let pub ← IO.ofExcept (Net.Url.parseServer "https://chat.example/lc")
    let cfg2 : LeanChat.Server.Config := { port := 0, log := false, publicUrls := [pub] }
    let (s2, addr2) ← Std.Async.Async.block (LeanChat.Server.start cfg2)
    try
      let port2 := match addr2 with
        | .v4 a => a.port
        | .v6 a => a.port
      let srv2 ← IO.ofExcept (Remote.Server.parse s!"http://127.0.0.1:{port2}")
      let bob ← (← Profile.resolve (some home.toString) (some "bob")).loadSecret
      discard <| Remote.register srv2 "bob" (armorKey bob.pub)
      let r ← (Remote.fetch srv2 bob).toBaseIO
      check "D39: a server whose --public-url is https://chat.example/lc, read at 127.0.0.1: 401, naming its URL"
        (match r with
         | .error e => contains (toString e) "another server" && contains (toString e) "https://chat.example:443/lc"
         | .ok _ => false)
    finally
      Std.Async.Async.block s2.shutdown
  finally
    IO.FS.removeDirAll home
    Std.Async.Async.block server.shutdown

end LeanChat.Test.Server.Access
