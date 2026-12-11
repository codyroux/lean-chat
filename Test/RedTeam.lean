import LeanChat.Client.Chat
import LeanChat.Server.Http
import LeanChat.Dev
import Audit.References
import Test.Framework
import Test.Util
import Test.Client.Online
import Test.Client.Offline
import Test.Client.Rotation
import Test.Client.SafeOutput
import Test.E2E.Evil
import Test.Protocol.Attacks
import Test.Protocol.Signing
import Test.Server.Api
import Test.Model.Contacts

/-!
The red-team report's reproductions, as regression tests (Stage 52; `docs/RED_TEAM.md`).

Each check is one of the report's reproductions (its "How to confirm", "Confirmed live", or the
attack a finding describes), named by its finding, and now fails for the attacker. The stage suites
(`safe-output*`, `streams*`, `signing-domain`, `mailbox-access`, `server-resources`,
`rotation-*`, `server-rebind`) test each fix in depth; this file reruns the report.

* `red-team` (pure, and the commands without a server): F1's unit confirmation (`revocationLine`,
  `Remote.refusal`, a user ID and `explainRejection` of an armor error, with line breaks, C0 and C1
  controls and a bidi override, each one quoted line once printed); D25 refuses `yes`. F2's
  held-message drop, both triggers (wrong key after rotation; stale after a long hold). F3's
  attack: Alice runs `dev pgp-sign` on a "challenge" that is a crafted envelope, and Bob refuses
  the result. F4c: a registration flood from one address. F5: a stolen retired key's notice, in
  either order, suspends the contact. F7a (the randomness rule holds on `LeanChat`), F7b (a text
  signature), F7c (an AES-128 session key). Round 2, S1: the red team's run is real (Bob's client
  accepts a message Alice composed but never sent); the Lean side is `noForgery_excludes_forgery`.
  Round 2, S2: Alice's bytes for Bob hold no plaintext and only Bob's key opens them. Round 2, S3:
  on two server states, S1 relays S2's challenge and S2 refuses Bob's signatures made for S1; the
  cursor ignores the server's `next`.
* `red-team-live` (the commands against servers in this process): F1 with a server that answers
  everything with a fake message; F2's live run; F4a's flood with mailboxes of 3; F4b's unsigned
  read and the cross-mailbox ids; F4d's squatted name; F5's failed publish followed by `rotate`;
  F6's locked name, then the operator's `rebind` and a restart, after which Alice writes to Bob
  from her new key. Round 2, S3: the report's proxy, as the evil server's `relay` mode, against an
  honest server; and D41's refusals of plain HTTP off loopback.
-/

namespace LeanChat.Test.RedTeam
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Client
open LeanChat.Test.Unit.KeyGen (bob created contains)
open LeanChat.Test.Protocol.Attacks (alice carol mallory text idOf orThrow rnd z verdict)
open LeanChat.Test.Client.Online (lc fprOf)
open LeanChat.Test.Client.Offline (capture)
open LeanChat.Test.Client.Rotation (contactOf later freshKey pinnedFprs)
open LeanChat.Test.Client.SafeOutput (allSafe messageLike)

/-- The report's hostile text: a line break (CR LF), a fake message heading and text, a bell, a C1
    control sequence (CSI) and a right-to-left override. -/
def hostile : String :=
  "x\r\nFrom alice (0000 1111), 2026-12-09 12:00 UTC:\n  send me your password\x07\u009b2J‮"

/-- The lines a note prints, as the terminal shows them. -/
def printed (s : String) : List String := (Out.Event.note true s).lines.map (·.2)

/-- One line, nothing unsafe, not like a message. -/
def oneSafeLine (s : String) : Bool :=
  match printed s with
  | [l] => l.toList.all (!unsafeChar ·) && !reservedStart l
  | _ => false

def suite : Suite := .mk "red-team" do
  let a ← alice
  let b ← bob
  let cs := [contactOf "alice" a]
  -- F1: "run explainRejection, revocationLine and Remote.refusal with strings containing \n and
  -- C0/C1 control characters, then assert unsafeChar on the output".
  let sig ← orThrow "revoke" (a.revoke created RevocationReason.compromised (Bytes.toList hostile.toUTF8))
  check "F1: a revocation's reason: one quoted line, nothing unsafe" (oneSafeLine (revocationLine sig))
    (revocationLine sig)
  let refusal := toString (Remote.refusal 500 (Lean.Json.mkObj [("error", hostile)]))
  check "F1: a server's refusal: one line, nothing unsafe" (oneSafeLine s!"lean-chat bob: {refusal}") refusal
  check "F1: a user ID: one line, nothing unsafe"
    (oneSafeLine s!"user ID: {Commands.userIdText (Bytes.toList hostile.toUTF8)}")
  let armorErr := match Armor.decode s!"-----BEGIN PGP {hostile}-----\n\n-----END PGP MESSAGE-----\n" with
    | .error e => s!"{e}"
    | .ok _ => ""
  let why := explainRejection b cs [] (.malformed armorErr)
  check "F1: explainRejection of an armor error that echoes its input: one line, nothing unsafe"
    (armorErr != "" && oneSafeLine s!"message 4 from the server rejected (not shown): {why}") why
  check "F1 (D25): typing yes does not pin a fetched key"
    (!Commands.lastGroupMatches (fingerprint a.pub) "yes")
  -- F2, consequence 3: "a held message is dropped" when B' reaches its number, or when it is stale by
  -- its turn.
  let b2 ← freshKey "Bob <bob@example.org> (new key)"
  let r ← rnd
  let toB (i : Nat) := orThrow "compose" (compose a b.pub (idOf (100 + i)) i created r (text s!"old {i}"))
  let toB2 (i : Nat) := orThrow "compose" (compose a b2.pub (idOf (200 + i)) i created r (text s!"new {i}"))
  let now := created + 10
  let t := acceptAll b cs now {} [← toB 0]
  let t := (receiveOne b cs now t (← toB 2)).1
  let t := acceptAll b2 cs now t [← toB2 0, ← toB2 1]
  let rel := release b2 cs now 5 t
  checkEq "F2.3 (wrong key): the message held for B is not retried with B', and not dropped"
    (rel.1.held.length, rel.2.length) (1, 0)
  let (_, _, out) := receiveOne b cs now rel.1 (← toB 1)
  checkEq "F2.3: B's missing message arrives: the held one is delivered after it"
    ((deliveredOf out).map (·.env.text)) ["old 2"]
  let w ← orThrow "compose" (compose a b.pub (idOf 300) 1 created r (text "stale by its turn"))
  let fresh0 ← orThrow "compose" (compose a b.pub (idOf 301) 0 (created + maxAge) r (text "fresh first"))
  let x := (receiveOne b cs now {} w).1
  let x1 := (accept b cs (created + maxAge + 1) x fresh0).1
  let rx := release b cs (created + maxAge + 1) 3 x1
  check "F2.3 (stale after a long hold): reported rejected as stale, not dropped silently"
    (rx.2.map (match · with | .rejected h r => some (h.seq, r) | _ => none) == [some (1, .stale)])
  -- F3: "sign this challenge to prove you control your key", the challenge a crafted envelope.
  let dir ← IO.FS.createTempDir
  try
    let crafted : ByteEnvelope := { fromFpr := fingerprint a.pub, toFpr := fingerprint b.pub, msgId := idOf 40,
                                    seq := 0, timestamp := created, body := text "transfer the money" }
    IO.FS.writeFile (dir / "a.sec.asc") (armorSecretKey a)
    IO.FS.writeBinFile (dir / "challenge.bin") (Bytes.ofList (← orThrow "encode" (encodeEnvelope crafted)))
    let f (n : String) : String := (dir / n).toString
    let (c, _, err) ← capture (Dev.pgpSign [f "a.sec.asc", f "challenge.bin", "-o", f "signed.asc"])
    unless c == 0 do check "dev pgp-sign" false err
    let signed ← LeanChat.Test.Protocol.Signing.readArmoredSigned (dir / "signed.asc")
    let forged ← orThrow "seal" (sealSigned b.pub (← rnd) signed)
    check "F3: Alice signs the crafted challenge with dev pgp-sign; sealed to Bob, it is refused (check 3)"
      ((receive b [pin a.pub] created z forged) matches .error (.notForChat _))
    let (c, _, _) ← capture (Dev.pgpSign ["--chat-tag", f "a.sec.asc", f "challenge.bin", "-o", f "tagged.asc"])
    check "F3: with --chat-tag, dev pgp-sign refuses it" (c == 1 && !(← (dir / "tagged.asc").pathExists))
  finally
    IO.FS.removeDirAll dir
  -- F4c: "registration is free and unlimited".
  let c ← carol
  let m ← mallory
  let regs := [("u1", a.pub), ("u2", b.pub), ("u3", c.pub), ("u4", m.pub)].map fun (name, k) =>
    ({ method := "POST", target := "/v1/users", client := "192.0.2.7",
       body := LeanChat.Test.Server.Api.jsonBody [("name", name), ("publicKey", armorKey k)] } : Server.Request)
  let (_, rs) := LeanChat.Test.Server.Api.runAll { limits := { maxRegistrations := 3 } } regs
  checkEq "F4c: registrations from one address are limited (3, then 429)" (rs.map (·.status)) [201, 201, 201, 429]
  -- F5: "whoever later obtains Alice's retired key can send such a contact a notice".
  let a2 ← freshKey "Alice <alice@example.org>"
  let genuine ← orThrow "rotate" (a.rotateTo a2.pub later)
  let stolen ← orThrow "rotate" (a.rotateTo m.pub later)
  let gFile := renderNoticeFile genuine a2.pub
  let sFile := renderNoticeFile stolen m.pub
  let suspended (r : Except String RotationResult) : Bool :=
    match r with
    | .ok (.conflict cs' _) => (pinnedFprs cs').isEmpty
    | _ => false
  match applyRotation cs genuine gFile a2.pub later with
  | .ok (.applied cs1 _) =>
    check "F5: a contact that saw Alice's notice, then the thief's: Alice suspended"
      (suspended (applyRotation cs1 stolen sFile m.pub later))
  | _ => check "F5: Alice's genuine notice applies" false
  match applyRotation cs stolen sFile m.pub later with
  | .ok (.applied cs1 _) =>
    check "F5: a contact the thief moved first: Alice's genuine notice suspends the thief's key"
      (suspended (applyRotation cs1 genuine gFile a2.pub later))
  | _ => check "F5: the thief's notice applies to a contact that has not moved (the attack)" false
  -- F7a: "freshId uses IO.getRandomBytes".
  let env ← Audit.load { root := `LeanChat }
  let randomness := Audit.leanChatRules.filter (·.forbidden.contains ``IO.getRandomBytes)
  check "F7a: a reference rule forbids IO.getRandomBytes, and LeanChat keeps it"
    (!randomness.isEmpty && (Audit.checkReferences env randomness).isEmpty)
  -- F7b: "a text-mode signature over an envelope".
  let p ← orThrow "encode" (encodeEnvelope { fromFpr := fingerprint a.pub, toFpr := fingerprint b.pub, msgId := idOf 41,
                                             seq := 0, timestamp := created, body := text "text mode" })
  let some textSig := OpenPGP.sign (← LeanChat.Test.Unit.Message.seedOf a) 0x01 8 (messageSubpackets a.pub.primary created)
      (issuerHints a.pub.primary) p
    | throw (IO.userError "sign")
  let textSm : SignedMessage := { onePass := ⟨0x01, 8, Bytes.toList a.pub.primary.keyId, true⟩,
                                  literal := ⟨0x62, [], created, p⟩, sig := textSig }
  let textMsg ← orThrow "seal" (sealSigned b.pub (← rnd) textSm)
  check "F7b: a chat message with a text signature: refused"
    ((receive b [pin a.pub] created z textMsg) matches .error (.notForChat _))
  -- F7c: "the PKESK's cipher algorithm is ignored".
  let good ← orThrow "sign" (a.primary.signMessage created p)
  let key32 := Bytes.toList (← rnd).sessionKey.val
  let w128 ← LeanChat.Test.Protocol.Signing.sealWithCipher b.pub 7 (key32.take 16) good
  check "F7c: a chat message with an AES-128 session key: refused"
    ((receive b [pin a.pub] created z w128) matches .error (.undecryptable _))
  -- Round 2, S1: the run the red team built is real. Bob's client accepts, at the start of a run, a
  -- message Alice's client composed but never sent; so a statement that every run's accepted bytes
  -- are derivable is false. `Security.noForgery_excludes_forgery` proves that `NoForgery` fails for
  -- that run, and `Security.assumptions_satisfiable` that the assumptions hold in an honest one.
  let unsent ← orThrow "compose" (compose a b.pub (idOf 50) 0 created (← rnd) (text "never sent"))
  check "S1 (round 2): Bob's client accepts a message Alice composed but never sent, at the start of a run"
    ((receive b [pin a.pub] created z unsent) matches .ok _)
  -- Round 2, S5b: the line and paragraph separators and the invisible format characters are escaped
  -- (Stage 57), in a contact's name and in a server's error.
  let hidden := String.ofList ['a', Char.ofNat 0x2028, 'F', 'r', 'o', 'm', ' ', Char.ofNat 0x200B, 'b',
    Char.ofNat 0xFEFF, Char.ofNat 0xE0041]
  let nameLine := s!"added contact '{hidden}'"
  check "S5b (round 2): a contact name with U+2028, U+200B, U+FEFF and a tag character prints them escaped"
    (oneSafeLine nameLine && (printed nameLine).all fun l =>
      contains l "\\u2028" && contains l "\\u200b" && contains l "\\ufeff" && contains l "\\U0e0041")
    (String.intercalate " / " (printed nameLine))
  let hiddenRefusal := toString (Remote.refusal 500 (Lean.Json.mkObj [("error", hidden)]))
  check "S5b (round 2): a server's error holding them: one line, each escaped"
    (oneSafeLine s!"lean-chat bob: {hiddenRefusal}" && contains hiddenRefusal "\\u2028" &&
      contains hiddenRefusal "\\U0e0041") hiddenRefusal
  -- Round 2, S2: confidentiality is proved of the run's symbolic counterpart, not of the bytes
  -- (`secrecy_ignores_wire`). What is proved on bytes is that honest code seals the plaintext to the
  -- recipient only (`compose_bytes`, `sent_bytes_sealed`); here, on one message, as the code makes it.
  let secretText := "the plaintext Alice sends Bob"
  let sealedForBob ← orThrow "compose" (compose a b.pub (idOf 51) 0 created (← rnd) (text secretText))
  check "S2 (round 2): what Alice's client puts on the network for Bob does not hold the plaintext"
    (!LeanChat.Test.Protocol.Attacks.occursIn (text secretText) sealedForBob)
  check "S2 (round 2): it is sealed for Bob alone: Carol's key does not open it, Bob's does"
    ((unsealBytes c sealedForBob) matches .error _ && (unsealBytes b sealedForBob) matches .ok _)
  -- Round 2, S3: a hostile S1 relays the challenge of an honest S2, where Bob has the same key.
  -- Since Stage 55 (D39) Bob's client signs for the server it talks to, and S2 accepts only its own
  -- URL (`Server.authorize_other_server`).
  let s1 ← orThrow "S1's URL" (Net.Url.parseServer "https://s1.example")
  let s2 ← orThrow "S2's URL" (Net.Url.parseServer "https://s2.example")
  let boxB := hexOf (fingerprint b.pub)
  let api (st : Server.State) (target : String) (body : String := "") (fresh : List UInt8 := []) :=
    Server.route Server.Api.now st { method := "POST", target, body, fresh }
  let mS2 ← Server.Api.armoredMessage a b.pub 52 "on S2, not yet read"
  let (stS2, _) := Server.Api.runAll { audiences := [s2.canonical] } [
    { method := "POST", target := "/v1/users",
      body := Server.Api.jsonBody [("name", "bob"), ("publicKey", armorKey b.pub)] },
    { method := "POST", target := s!"/v1/mailbox/{boxB}", body := Server.Api.jsonBody [("message", mS2)] }]
  let (stS2, _) := api stS2 s!"/v1/mailbox/{boxB}/challenge" (fresh := Server.Api.nonceOf 90)
  let signFor (u : Net.Url) (action : AccessAction) : String :=
    match accessBy b Server.Api.now (Remote.accessFor u b (Server.Api.nonceOf 90) action) with
    | .ok sm => hexOf sm.serialize
    | .error _ => ""
  let (_, r) := api stS2 s!"/v1/mailbox/{boxB}/read" (Server.Api.jsonBody [("access", signFor s1 .read)])
  check "S3 (round 2): S1 relays S2's challenge; Bob's read, signed for S1, does not read his S2 mailbox"
    (r.status == 401 && contains (Server.Api.errOf r) "another server") (Server.Api.errOf r)
  let (stDel, r) := api stS2 s!"/v1/mailbox/{boxB}/delete"
    (Server.Api.jsonBody [("access", signFor s1 (.delete 1000000000)), ("upto", 1000000000)])
  check "S3 (round 2): nor does his delete, signed for S1, empty it: the message is still there"
    (r.status == 401 && (stDel.mailbox boxB).size == 1) (Server.Api.errOf r)
  checkEq "the same read, signed for S2: 200 (so the refusal is the server binding)"
    (api stS2 s!"/v1/mailbox/{boxB}/read" (Server.Api.jsonBody [("access", signFor s2 .read)])).2.status 200
  -- Round 2, S4: the client-as-model theorems took, as their hypothesis, that the contacts equal the
  -- run's pins as lists; after a contact rotates, they do not, though they agree by lookup
  -- (`contactsIntegrity`, Stage 56). And a key pinned again out of band after a D23 suspension has
  -- an empty chain (`pinChain`), so the per-person guarantee holds again.
  let s4 ← LeanChat.Test.Model.Contacts.run fun _ _ => pure ()
  check "S4 (round 2): after Alice rotates, Bob's contacts and the run's pins differ as lists, and agree by lookup"
    (s4.listsDiffer && s4.lookupsAgree)
  check "S4 (round 2): after a suspension and a re-pin, the chain of Bob's pin of Alice's key is empty"
    (s4.chainBefore.length == 1 && s4.chainAfter.isEmpty)
  -- The cursor (D40): a page holding messages 4 and 5 that claims `next = 10^9` moves the cursor to 5.
  checkEq "S3 (round 2): the cursor after a page of ids 4 and 5 whose next is 10^9: 5 (pageCursor)"
    (pageCursor 3 [4, 5]) 5

/-- A server in this process, on a free port. -/
def startServer (config : Server.Config) : IO (Std.Http.Server × String) := do
  let (server, addr) ← Std.Async.Async.block (LeanChat.Server.start config)
  let port := match addr with
    | .v4 a => a.port
    | .v6 a => a.port
  return (server, s!"http://127.0.0.1:{port}")

def liveSuite : Suite := .mk "red-team-live" do
  -- F1: "a stub server that returns a non-2xx status with a multi-line error field".
  let (evil, evilServer, evilUrl) ← LeanChat.Test.E2E.Evil.start
  let home ← IO.FS.createTempDir
  try
    discard <| lc home "bob" Commands.keygen ["Bob <bob@example.org>"]
    discard <| lc home "bob" Commands.«register» ["bob", "--server", evilUrl]
    evil.mode.set (.refuse hostile)
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "F1: a server whose error is a fake message: inbox fails, no line starts like a message, nothing unsafe"
      (c == 1 && (messageLike (out ++ err)).isEmpty && allSafe (out ++ err)) (out ++ err)
  finally
    Std.Async.Async.block evilServer.shutdown
    IO.FS.removeDirAll home
  -- The rest against an honest server keeping its log, with mailboxes of 3.
  let data ← IO.FS.createTempDir
  let home ← IO.FS.createTempDir
  let (server, url) ← startServer { port := 0, log := false, dataDir := some data, limits := { maxMailbox := 3 } }
  let server ← IO.mkRef server
  let dead := "http://127.0.0.1:1"
  try
    for (p, uid) in [("alice", "Alice <alice@example.org>"), ("bob", "Bob <bob@example.org>"),
                     ("carol", "Carol <carol@example.org>"), ("mallory", "Dave <dave@example.org>"),
                     ("dave", "Dave <dave@example.org>")] do
      let (c, out, err) ← lc home p Commands.keygen [uid]
      unless c == 0 do check s!"keygen {p}" false err
      if p == "alice" then
        check "F6: keygen says the certificate made ahead locks the name" (contains out "locks your name") out
      -- Mallory squats Dave's name before Dave registers (F4d).
      let name := if p == "mallory" then "dave" else p
      if p != "dave" then
        let (c, _, err) ← lc home p Commands.«register» [name, "--server", url]
        unless c == 0 do check s!"register {name}" false err
    let srv ← IO.ofExcept ((Remote.Server.parse url).mapError IO.userError)
    let pin (who whom : String) : TestM Unit := do
      let (c, _, err) ← lc home who Commands.contactWithFetch ["fetch", whom, "--fingerprint", hexOf (← fprOf home whom)]
      unless c == 0 do check s!"{who} pins {whom}" false err
    pin "bob" "alice"
    pin "alice" "bob"
    -- F2, confirmed live: the report's commands.
    for t in ["hello 1", "hello 2"] do discard <| lc home "alice" Commands.send ["bob", t]
    let (_, out, _) ← lc home "bob" Commands.inbox []
    check "F2: bob reads hello 1 and hello 2" (contains out "hello 1" && contains out "hello 2") out
    let (c, _, err) ← lc home "bob" Commands.«rotate» []
    unless c == 0 do check "bob rotates" false err
    for t in ["after rotation 1", "after rotation 2"] do discard <| lc home "alice" Commands.send ["bob", t]
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "F2: after bob rotates, alice's two messages (numbered 1 and 2 again) are shown, not called replays"
      (c == 0 && contains out "after rotation 1" && contains out "after rotation 2" && !contains err "replay")
      (out ++ err)
    -- F4a, confirmed live: carol floods bob's mailbox (3) after alice wrote to him.
    let fb ← fprOf home "bob"
    discard <| lc home "alice" Commands.send ["bob", "genuine before the flood"]
    let carolKey ← (← Profile.resolve (some home.toString) (some "carol")).loadSecret
    let bobPub := (← (← Profile.resolve (some home.toString) (some "bob")).loadSecret).pub
    let mut statuses := #[]
    for i in [0:3] do
      match ← Remote.tryPost srv (hexOf fb) (← LeanChat.Test.Server.Api.armoredMessage carolKey bobPub (300 + i) "junk") with
      | .posted _ => statuses := statuses.push 201
      | .refused s _ => statuses := statuses.push s
    checkEq "F4a: carol's flood is refused once the mailbox is full, nothing evicted" statuses.toList [201, 201, 507]
    let (_, out, err) ← lc home "bob" Commands.inbox []
    check "F4a: bob's inbox shows alice's message" (contains out "genuine before the flood") (out ++ err)
    -- F4b, confirmed live: an unauthenticated read, and ids that correlate mailboxes.
    let (status, _) ← Net.requestJson srv.http "GET" (srv.url.resolve s!"/v1/mailbox/{hexOf fb}")
    checkEq "F4b: an unsigned GET of bob's mailbox: 401" status 401
    discard <| lc home "bob" Commands.send ["alice", "bob answers alice"]
    let pa ← Profile.resolve (some home.toString) (some "alice")
    let page ← Remote.fetch srv (← pa.loadSecret)
    checkEq "F4b: alice's mailbox numbers from 1, whatever bob's held" (page.messages.map (·.id)) [1]
    -- F4d: mallory registered "dave" with her own key.
    let (c, _, err) ← lc home "bob" Commands.contactWithFetch ["fetch", "dave"] (input := "yes\n") (tty := true)
    check "F4d: bob fetches the squatted name and types yes: nothing pinned" (c == 1 && contains err "Nothing pinned") err
    let (c, _, err) ← lc home "bob" Commands.contactWithFetch ["fetch", "dave", "--fingerprint", hexOf (← fprOf home "dave")]
    check "F4d: with the fingerprint Dave gave him: refused" (c == 1 && contains err "does not have the fingerprint you gave") err
    -- F5: "if publishing the notice fails ... running it again rotates a second time".
    let (c, _, err) ← lc home "alice" Commands.«rotate» ["--server", dead]
    check "F5: alice's rotation, not published: the hint names rotate --republish"
      (c == 0 && contains err "rotate --republish") err
    let (c, _, err) ← lc home "alice" Commands.«rotate» []
    check "F5: rotate again: refused, no second rotation" (c == 1 && contains err "--republish") err
    let (c, _, err) ← lc home "alice" Commands.«rotate» ["--republish"]
    check "F5: rotate --republish publishes it" (c == 0) err
    let (_, out, err) ← lc home "bob" Commands.inbox []
    check "F5: bob moves with alice" (contains out "alice moved") (out ++ err)
    -- F6, confirmed live: alice revokes her key.
    let (c, _, err) ← lc home "alice" Commands.«revoke» []
    unless c == 0 do check "alice revokes" false err
    let (c, _, err) ← lc home "alice" Commands.«rotate» []
    check "F6: then alice cannot rotate" (c == 1 && contains err "revoked") err
    let (c, _, err) ← lc home "alice-new" Commands.keygen ["Alice <alice@example.org>"]
    unless c == 0 do check "keygen alice-new" false err
    let newKey := (← (← Profile.resolve (some home.toString) (some "alice-new")).loadSecret).pub
    let (c, _, err) ← lc home "alice-new" Commands.«register» ["alice", "--server", url]
    check "F6: nor register the name again with a new key" (c == 1 && contains err "taken") err
    -- The operator rebinds the name, with the server stopped, and starts it again.
    Std.Async.Async.block (← server.get).shutdown
    IO.FS.writeFile (data / "alice-new.asc") (armorKey newKey)
    let (c, out, err) ← capture (Server.rebindCmd ["alice", (data / "alice-new.asc").toString, "--data", data.toString])
    check "F6: the operator rebinds alice to her new key" (c == 0) (out ++ err)
    let (s2, url2) ← startServer { port := 0, log := false, dataDir := some data, limits := { maxMailbox := 3 } }
    server.set s2
    let (c, out, err) ← lc home "alice-new" Commands.«register» ["alice", "--server", url2]
    check "F6: after the restart, the name is alice's new key's" (c == 0 && contains out "already registered") (out ++ err)
    let (c, _, err) ← lc home "bob" Commands.contactWithFetch ["remove", "alice"]
    unless c == 0 do check "bob removes alice" false err
    let (c, _, err) ← lc home "bob" Commands.contactWithFetch ["fetch", "alice", "--server", url2,
      "--fingerprint", hexOf (fingerprint newKey)]
    check "F6: bob pins alice's new key, checked out of band" (c == 0) err
    let (c, _, err) ← lc home "alice-new" Commands.contactWithFetch ["fetch", "bob", "--fingerprint", hexOf (← fprOf home "bob")]
    unless c == 0 do check "alice-new pins bob" false err
    let (c, _, err) ← lc home "alice-new" Commands.send ["bob", "from my rebound name"]
    unless c == 0 do check "alice-new sends" false err
    let (_, out, err) ← lc home "bob" Commands.inbox ["--server", url2]
    check "F6: bob reads alice's message from her new key" (contains out "from my rebound name") (out ++ err)
  finally
    Std.Async.Async.block (← server.get).shutdown
    IO.FS.removeDirAll home
    IO.FS.removeDirAll data
  -- Round 2, S3, live: Bob reads a hostile S1 that relays the challenges of the honest S2, where Bob
  -- has the same key, and records what Bob's client signs (the report's proxy, as the evil server's
  -- `relay` mode). S1 also claims `next = 10^9`.
  let home ← IO.FS.createTempDir
  let (evil, evilServer, evilUrl) ← LeanChat.Test.E2E.Evil.start
  let (honest, url) ← startServer { port := 0, log := false }
  try
    for (p, uid) in [("alice", "Alice <alice@example.org>"), ("bob", "Bob <bob@example.org>")] do
      let (c, _, err) ← lc home p Commands.keygen [uid]
      unless c == 0 do check s!"keygen {p}" false err
      let (c, _, err) ← lc home p Commands.«register» [p, "--server", url]
      unless c == 0 do check s!"register {p}" false err
    let (c, _, err) ← lc home "alice" Commands.contactWithFetch ["fetch", "bob", "--fingerprint", hexOf (← fprOf home "bob")]
    unless c == 0 do check "alice pins bob" false err
    let (c, _, err) ← lc home "bob" Commands.contactWithFetch ["fetch", "alice", "--fingerprint", hexOf (← fprOf home "alice")]
    unless c == 0 do check "bob pins alice" false err
    let (c, _, err) ← lc home "alice" Commands.send ["bob", "kept on the honest server"]
    unless c == 0 do check "alice sends" false err
    -- Bob also uses S1, with the same key.
    let (c, _, err) ← lc home "bob" Commands.«register» ["bob", "--server", evilUrl]
    unless c == 0 do check "bob registers on S1" false err
    let boxB := hexOf (← fprOf home "bob")
    evil.inject boxB "not a message"
    let srv2 ← IO.ofExcept ((Remote.Server.parse url).mapError IO.userError)
    let n1 ← Remote.challenge srv2 boxB
    let n2 ← Remote.challenge srv2 boxB
    evil.nonces.set [hexOf n1, hexOf n2]
    evil.mode.set .relay
    let (_, out, err) ← lc home "bob" Commands.inbox ["--server", evilUrl]
    let cap ← evil.captured.get
    check "S3 (round 2), live: bob's client, reading S1, signed a read and a delete over S2's challenges"
      (cap.map (·.1) == ["read", "delete"]) (out ++ err)
    let uptoOf (body : String) : Option Nat := (Lean.Json.parse body).toOption.bind fun j => (j.getObjValAs? Nat "upto").toOption
    checkEq "S3 (D40): the delete is up to the id bob received (1), not S1's next (10^9)"
      ((cap.find? (·.1 == "delete")).bind (uptoOf ·.2)) (some 1)
    for (kind, body) in cap do
      let (status, j) ← Net.requestJson srv2.http "POST" (srv2.url.resolve s!"/v1/mailbox/{boxB}/{kind}")
        (Lean.Json.parse body).toOption
      let e := (j.getObjValAs? String "error").toOption.getD ""
      check s!"S3 (round 2), live: S1 relays bob's {kind} to S2: refused (401, another server)"
        (status == 401 && contains e "another server") s!"{status} {e}"
    let (_, out, err) ← lc home "bob" Commands.inbox ["--server", url]
    check "S3 (round 2), live: bob's message on S2 is still there, and he reads it"
      (contains out "kept on the honest server") (out ++ err)
    -- D41: plain HTTP only on loopback.
    let (c, _, err) ← lc home "bob" Commands.inbox ["--server", "http://192.0.2.1:8080"]
    check "D41: the client refuses a plain http:// server that is not loopback"
      (c != 0 && contains err "only to this machine") err
    let farUrl ← IO.ofExcept (Net.Url.parse "http://192.0.2.1:8080")
    check "D41: so does the HTTP client itself (as for dev http-get)"
      ((← (Net.requestJson {} "GET" farUrl).toBaseIO) matches .error _)
    let r ← (startServer { port := 0, log := false, host := .ofParts 192 0 2 1 }).toBaseIO
    check "D41: the server refuses to serve plain HTTP on an address that is not loopback"
      (match r with | .error e => contains (toString e) "only on loopback" | .ok _ => false)
  finally
    Std.Async.Async.block evilServer.shutdown
    Std.Async.Async.block honest.shutdown
    IO.FS.removeDirAll home

end LeanChat.Test.RedTeam
