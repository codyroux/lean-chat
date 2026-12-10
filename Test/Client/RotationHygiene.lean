import LeanChat.Client.Online
import LeanChat.Server.Http
import Test.Framework
import Test.Util
import Test.Client.Online
import Test.Client.Rotation
import Test.Server.Api

/-!
Rotation hygiene (Stage 51, red-team F5 and F6; D31, D32).

* `rotation-conflict` (`Client.applyRotation`, pure): a key names one successor, so a second notice
  from a key a contact moved away from, naming another key, is a conflict. Mallory, with Alice's
  stolen old key, names her own key: if Bob saw Alice's genuine notice first, Mallory's suspends
  Alice; if Bob adopted Mallory's first, Alice's genuine one suspends her (the report's attack, in
  both orders). The same notice again is stale, not a conflict; a notice that does not verify under
  the former key changes nothing. A contact pinned out of band since the former key is not
  suspended, but told. An update file with a conflict applies it.
* `server-rebind` (`Server.rebind`, pure; `lean-chat-server rebind`): a revoked key locks Alice's
  name (rotation 409, registration 409); the operator binds it to her new key; she can then rotate
  from it. A key already registered, an unknown name, a key that cannot be used: refused. The event
  survives the log. The command, on a data directory: the next start serves the new key; usage
  errors exit 2, refusals 1.
* `rotation-republish` (the commands, against the server in this process): a rotation whose
  publication fails is kept, with a hint naming `rotate --republish`; `rotate` then refuses; `rotate
  --republish` publishes it, and Bob moves. Again: nothing to do. A profile that rotated twice without
  publishing (as before Stage 51, its notices lost): `--republish` signs the chain again from the
  key the server holds, and Bob follows it in one `inbox`. Former keys expire 30 days after the
  rotation (`Profile.expireFormer`), not while a notice is unpublished, and not with
  `--keep-former`. `revoke`'s retry hint; `keygen` says what the certificate locks.
-/

namespace LeanChat.Test.Client.RotationHygiene
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Client
open LeanChat.Test.Unit.KeyGen (contains)
open LeanChat.Test.Protocol.Attacks (alice carol mallory orThrow)
open LeanChat.Test.Client.Online (lc fprOf)
open LeanChat.Test.Client.Offline (capture)
open LeanChat.Test.Client.Rotation (contactOf later freshKey pinnedFprs)
open LeanChat.Test.Server.Api (jsonBody errOf)

def applied (r : Except String RotationResult) : IO (List Contact) :=
  match r with
  | .ok (.applied cs _) => pure cs
  | .ok _ => throw (IO.userError "not applied: another result")
  | .error e => throw (IO.userError s!"not applied: {e}")

def conflictSuite : Suite := .mk "rotation-conflict" do
  let a ← alice
  let c ← carol
  let m ← mallory
  let a2 ← freshKey "Alice <alice@example.org>"
  let genuine ← orThrow "rotate" (a.rotateTo a2.pub later)
  let forged ← orThrow "rotate" (a.rotateTo m.pub later)
  let gFile := renderNoticeFile genuine a2.pub
  let fFile := renderNoticeFile forged m.pub
  let cs := [contactOf "alice" a, contactOf "carol" c]
  -- Bob sees Alice's genuine notice, then Mallory's.
  let cs1 ← applied (applyRotation cs genuine gFile a2.pub later)
  match applyRotation cs1 forged fFile m.pub later with
  | .ok (.conflict cs' msg) =>
    IO.println s!"    {msg}"
    check "genuine, then forged: a conflict; Alice is suspended, Carol is not"
      (pinnedFprs cs' == [fingerprint c.pub] && ((cs'.find? (·.name == "alice")).bind (·.suspended)).isSome)
    check "and the reason says the key named two successors" (contains msg "named two different keys") msg
  | _ => check "genuine, then forged: a conflict" false
  -- Bob adopts Mallory's notice first (the report's attack), then sees Alice's.
  let cs2 ← applied (applyRotation cs forged fFile m.pub later)
  check "forged first: Bob moved to Mallory's key (it verifies under Alice's old key)"
    (pinnedFprs cs2 == [fingerprint m.pub, fingerprint c.pub])
  match applyRotation cs2 genuine gFile a2.pub later with
  | .ok (.conflict cs' _) =>
    check "then Alice's genuine notice: a conflict, and Mallory's key is no longer used"
      (pinnedFprs cs' == [fingerprint c.pub])
  | _ => check "forged, then genuine: a conflict" false
  check "the same notice again: stale, not a conflict" (applyRotation cs1 genuine gFile a2.pub later matches .ok (.stale _))
  -- A notice claiming Alice's old key, signed by Mallory's own key: it does not verify.
  let claimed ← orThrow "rotate" (m.rotateTo c.pub later)
  let bogus : SignedMessage := { claimed with literal := { claimed.literal with data := (Rotation.mk (fingerprint a.pub) (fingerprint c.pub)).encode } }
  check "a notice that does not verify under the former key: stale, nothing suspended"
    (match applyRotation cs1 bogus "" c.pub later with
     | .ok (.stale _) => true
     | _ => false)
  -- Pinned out of band since: told, not suspended.
  let a3 ← freshKey "Alice <alice@example.org>"
  let repinned := cs1.map fun x =>
    if x.name == "alice" then
      { x with fingerprint := fingerprint a3.pub, key := a3.pub, rotatedFrom := none,
               former := x.former ++ [{ fingerprint := fingerprint a2.pub, key := a2.pub, rotatedFrom := some (fingerprint a.pub) }] }
    else x
  match applyRotation repinned forged fFile m.pub later with
  | .ok (.conflict cs' msg) =>
    check "a contact pinned out of band since the key: told, still used"
      (pinnedFprs cs' == [fingerprint a3.pub, fingerprint c.pub] && contains msg "still used") msg
  | _ => check "pinned out of band since: a conflict" false
  -- An update file.
  match applyUpdate cs1 (.rotation forged fFile m.pub) later with
  | .ok (cs', [msg]) =>
    check "an update file with a conflicting notice: applied, with the reason"
      (pinnedFprs cs' == [fingerprint c.pub] && contains msg "two different keys") msg
  | _ => check "an update file with a conflicting notice" false

def rebindSuite : Suite := .mk "server-rebind" do
  let a ← alice
  let c ← carol
  let a2 ← freshKey "Alice <alice@example.org>"
  let a3 ← freshKey "Alice <alice@example.org>"
  let now := LeanChat.Test.Server.Api.now
  let reg (name : String) (k : KeyBlock) : Server.Request :=
    { method := "POST", target := "/v1/users", body := jsonBody [("name", name), ("publicKey", armorKey k)] }
  let rot (name text : String) : Server.Request :=
    { method := "POST", target := s!"/v1/users/{name}/rotation", body := jsonBody [("notice", text)] }
  let revq (name text : String) : Server.Request :=
    { method := "POST", target := s!"/v1/users/{name}/revocation", body := jsonBody [("revocation", text)] }
  let cert ← orThrow "revoke" (a.revoke later RevocationReason.noReason [])
  let toA2 ← orThrow "rotate" (a.rotateTo a2.pub later)
  let (st, rs) := LeanChat.Test.Server.Api.runAll {} [reg "alice" a.pub, reg "carol" c.pub,
    revq "alice" (armorRevocation cert), rot "alice" (renderNoticeFile toA2 a2.pub), reg "alice" a2.pub]
  checkEq "a leaked certificate locks Alice's name: no rotation, no registration (409)"
    (rs.map (·.status)) [201, 201, 201, 409, 409]
  match Server.rebind now st "alice" (armorKey a2.pub) with
  | .error e => check "the operator rebinds alice" false e
  | .ok e =>
    let st1 := st.apply e
    let look := Server.lookup st1 "alice"
    checkEq "rebound: the name holds Alice's new key"
      ((look.body.getObjValAs? String "fingerprint").toOption) (some (hexOf (fingerprint a2.pub)))
    checkEq "the old key's revocation is still served"
      ((look.body.getObjValAs? (Array String) "revocations").toOption.map (·.size)) (some 1)
    let next ← orThrow "rotate" (a2.rotateTo a3.pub later)
    checkEq "Alice can rotate from the rebound key" (Server.route now st1 (rot "alice" (renderNoticeFile next a3.pub))).2.status 201
    let replayed := ({} : Server.State).applyAll ((st1.compacted.map Server.Event.toJson).filterMap
      fun j => (Server.Event.fromJson? j).toOption)
    checkEq "the rebind survives the log" (Server.lookup replayed "alice").body.compress look.body.compress
  check "rebinding to a key already registered: refused"
    (match Server.rebind now st "alice" (armorKey c.pub) with
     | .error e => contains e "already registered"
     | .ok _ => false)
  check "rebinding a name nobody registered: refused" (Server.rebind now st "nobody" (armorKey a2.pub) matches .error _)
  check "rebinding to a revoked key: refused"
    (Server.rebind now st "carol" (armorKey (a3.pub.addRevocation (← orThrow "revoke" (a3.revoke later 2 [])))) matches .error _)
  -- The command, on a data directory.
  let dir ← IO.FS.createTempDir
  try
    let h ← IO.FS.Handle.mk (Server.logPath dir) .write
    for e in st.compacted do h.putStr e.render
    h.flush
    let keyFile := dir / "alice2.asc"
    IO.FS.writeFile keyFile (armorKey a2.pub)
    let (code, out, err) ← capture (Server.rebindCmd ["alice", keyFile.toString, "--data", dir.toString])
    IO.println s!"    {out.trimAscii}"
    check "lean-chat-server rebind: done, and says contacts must check the key"
      (code == 0 && contains out "bound to the key" && contains out "contact fetch alice") (out ++ err)
    let l ← Server.loadData dir {}
    checkEq "the next start serves the new key"
      (((Server.lookup l.state "alice").body.getObjValAs? String "fingerprint").toOption) (some (hexOf (fingerprint a2.pub)))
    let (code, _, err) ← capture (Server.rebindCmd ["alice", keyFile.toString, "--data", dir.toString])
    check "again: the key is already registered (exit 1)" (code == 1 && contains err "already registered") err
    let (code, _, _) ← capture (Server.rebindCmd ["alice", keyFile.toString])
    checkEq "without --data: usage error (exit 2)" code 2
    let (code, _, _) ← capture (Server.rebindCmd ["alice"])
    checkEq "without a key file: usage error (exit 2)" code 2
  finally
    IO.FS.removeDirAll dir

def republishSuite : Suite := .mk "rotation-republish" do
  let (server, addr) ← Std.Async.Async.block (LeanChat.Server.start { port := 0, log := false })
  let port := match addr with
    | .v4 a => a.port
    | .v6 a => a.port
  let url := s!"http://127.0.0.1:{port}"
  let dead := "http://127.0.0.1:1"
  let home ← IO.FS.createTempDir
  let serverKey (name : String) : IO (Option String) := do
    let srv ← IO.ofExcept (Remote.Server.parse url)
    return (← Remote.lookup srv name).map (·.fingerprint)
  try
    for (p, uid) in [("alice", "Alice <alice@example.org>"), ("bob", "Bob <bob@example.org>")] do
      let (c, out, err) ← lc home p Commands.keygen [uid]
      unless c == 0 do check s!"keygen {p}" false err
      if p == "alice" then
        check "keygen says what the certificate locks" (contains out "locks your name") out
      let (c, _, err) ← lc home p Commands.«register» [p, "--server", url]
      unless c == 0 do check s!"register {p}" false err
    let pa ← Profile.resolve (some home.toString) (some "alice")
    discard <| lc home "bob" Commands.contactWithFetch ["fetch", "alice", "--fingerprint", hexOf (← fprOf home "alice")]
    discard <| lc home "alice" Commands.contactWithFetch ["fetch", "bob", "--fingerprint", hexOf (← fprOf home "bob")]
    -- A rotation whose publication fails.
    let (c, out, err) ← lc home "alice" Commands.«rotate» ["--server", dead]
    check "a rotation whose publication fails: done, with the hint naming --republish"
      (c == 0 && contains err "not published" && contains err "rotate --republish") (out ++ err)
    checkEq "the notice is kept" (← pa.loadPendingRotations).length 1
    let (c, _, err) ← lc home "alice" Commands.«rotate» []
    check "rotate again: refused until it is published" (c == 1 && contains err "--republish") err
    let (c, out, err) ← lc home "alice" Commands.«rotate» ["--republish"]
    check "rotate --republish: published" (c == 0 && contains out "published 1 rotation notice") (out ++ err)
    checkEq "nothing is kept any more" (← pa.loadPendingRotations).length 0
    checkEq "the server holds Alice's new key" (← serverKey "alice") (some (hexOf (← fprOf home "alice")))
    let (c, out, _) ← lc home "alice" Commands.«rotate» ["--republish"]
    check "again: nothing to republish" (c == 0 && contains out "nothing to republish") out
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "bob's inbox: alice moved" (c == 0 && contains out "alice moved") (out ++ err)
    -- Two rotations, their notices lost (as a profile rotated twice before Stage 51 would be).
    for _ in [0:2] do
      let (c, _, err) ← lc home "alice" Commands.«rotate» ["--server", dead]
      unless c == 0 do check "rotate (publication fails)" false err
      pa.savePendingRotations []
    let (c, out, err) ← lc home "alice" Commands.«rotate» ["--republish"]
    check "two unpublished rotations, notices lost: --republish signs the chain again (2 notices)"
      (c == 0 && contains out "published 2 rotation notice") (out ++ err)
    checkEq "the server holds Alice's newest key" (← serverKey "alice") (some (hexOf (← fprOf home "alice")))
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "bob follows both in one inbox"
      (c == 0 && (out.splitOn "alice moved").length == 3) (out ++ err)
    let (c, out, err) ← lc home "alice" Commands.send ["bob", "from my third key"]
    check "alice sends from her newest key" (c == 0) (out ++ err)
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "and accepts alice's message from her newest key" (c == 0 && contains out "from my third key") (out ++ err)
    -- Former keys expire.
    let formerNow := (← pa.loadFormerSecrets).length
    checkEq "alice has three former keys" formerNow 3
    let t ← KeyGen.now
    checkEq "within 30 days, nothing expires" (← pa.expireFormer (t + 86400)) []
    let said ← pa.expireFormer (t + Protocol.maxAge + 60)
    IO.println s!"    {said.headD ""}"
    check "after 30 days, all three are deleted, with a notice"
      (said.length == 3 && (← pa.loadFormerSecrets).isEmpty && said.all (contains · "deleted the former key")) (toString said)
    let (c, _, err) ← lc home "alice" Commands.«rotate» ["--keep-former"]
    unless c == 0 do check "rotate --keep-former" false err
    checkEq "--keep-former: the key is kept after 30 days" (← pa.expireFormer (t + Protocol.maxAge + 60)) []
    let (c, _, err) ← lc home "alice" Commands.«rotate» ["--server", dead]
    unless c == 0 do check "rotate (publication fails)" false err
    checkEq "while a notice is unpublished, nothing expires" (← pa.expireFormer (t + Protocol.maxAge + 60)) []
    check "FormerInfo.expired: at 30 days, unless kept"
      (({ rotated := 0 } : FormerInfo).expired Protocol.maxAge && !({ rotated := 0 } : FormerInfo).expired (Protocol.maxAge - 1) &&
        !({ rotated := 0, keep := true } : FormerInfo).expired (10 * Protocol.maxAge))
    -- revoke's hint.
    let (c, _, err) ← lc home "bob" Commands.«revoke» ["--reason", "retired", "--server", dead]
    check "revoke whose publication fails: the hint says to run revoke again"
      (c == 0 && contains err "run lean-chat revoke again") err
  finally
    IO.FS.removeDirAll home
    Std.Async.Async.block server.shutdown

end LeanChat.Test.Client.RotationHygiene
