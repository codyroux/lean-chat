import LeanChat.Client.Online
import LeanChat.Server.Http
import Test.Framework
import Test.Util
import Test.Client.Online
import Test.Server.Api
import Test.Unit.Revocation

/-!
Rotation and revocation in the client and server (Stage 42).

* `contacts-update` (`Client.Contacts`, pure): Alice's rotation moves her contact to the new key (the
  old one is no longer pinned, and is kept as a former key with the notice); applying it again is
  stale; a notice about a key nobody pinned is unknown; a rotation to a key pinned for another
  contact, or from a revoked key, is refused. A revocation of Alice's key makes her contact unused,
  and says why. D23: a revocation for compromise of the key Alice rotated from suspends her new key;
  one for "superseded" does not. A message from Alice's old key, after her rotation: refused at check
  2, with the reason. Update files: a notice file, a certificate, a revoked key. Contacts JSON
  (version 2) keeps every field; version 1 still reads.
* `server-rotation` (`Server.route`, pure): Alice's rotation (201; the name now holds the new key; the
  old key's mailbox stays open); a notice signed by another key, to a key already registered, or from
  a revoked key: refused. Revocations of her current and former keys (201), again (409), by a key
  that is not hers (400). `lookup` serves the notices and revocations. The log, compacted and
  replayed, gives the same answers.
* `rotation-cli` (the commands, offline, in a temporary home): `keygen` writes `revocation.asc`;
  Alice rotates (`rotate -o`), Bob imports the notice; Alice's next message (number 1 of her new key)
  is accepted, one sealed with her old key before is refused with the reason; Alice revokes her key
  (`revoke -o`), Bob imports it; sending to her is refused, and so is anything from her.
* `rotation-online` (against the server in this process): Alice rotates and the notice is published;
  Bob's next `inbox` moves her contact and delivers her new message; Alice revokes; Bob's `send` to her
  finds the revocation and is refused. Alice's `inbox` reads her former key's mailbox.
-/

namespace LeanChat.Test.Client.Rotation
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Client
open LeanChat.Test.Unit.KeyGen (contains created)
open LeanChat.Test.Protocol.Attacks (alice carol mallory orThrow idOf text)
open LeanChat.Test.Client.Online (lc fprOf)
open LeanChat.Test.Server.Api (jsonBody errOf)

def contactOf (name : String) (b : SecretKeyBlock) : Contact :=
  { name, fingerprint := fingerprint b.pub, key := b.pub }

def later : Nat := created + 86400

def isOk {α : Type} (r : Except String α) : Bool := r matches .ok _

def errText {α : Type} : Except String α → String
  | .ok _ => ""
  | .error e => e

/-- A fresh key for a test user. -/
def freshKey (uid : String) : IO SecretKeyBlock := KeyGen.generateIO (Bytes.toList (Bytes.ofString uid))

def pinnedFprs (cs : List Contact) : List (List UInt8) := (pinned cs).map (·.1)

def contactsSuite : Suite := .mk "contacts-update" do
  let a ← alice
  let c ← carol
  let m ← mallory
  let a2 ← freshKey "Alice <alice@example.org>"
  let cs := [contactOf "alice" a, contactOf "carol" c]
  let n ← orThrow "rotate" (a.rotateTo a2.pub later)
  let file := renderNoticeFile n a2.pub
  let cs1 ← match applyRotation cs n file a2.pub later with
    | .ok (.applied cs' _) => pure cs'
    | _ => throw (IO.userError "rotation not applied")
  check "Alice's rotation: her new key is pinned, her old key is not"
    (pinnedFprs cs1 == [fingerprint a2.pub, fingerprint c.pub])
  let alice1 := (cs1.find? (·.name == "alice")).get!
  check "her old key is kept as a former key, with the notice, and the new key says where it came from"
    (alice1.former.map (·.fingerprint) == [fingerprint a.pub] && alice1.former.all (·.notice == some file) &&
      alice1.rotatedFrom == some (fingerprint a.pub))
  check "applying it again: stale" (applyRotation cs1 n file a2.pub later matches .ok (.stale _))
  let nm ← orThrow "rotate" (m.rotateTo a2.pub later)
  check "a notice about a key nobody pinned: unknown"
    (applyRotation cs nm (renderNoticeFile nm a2.pub) a2.pub later matches .ok .unknown)
  let toCarol ← orThrow "rotate" (a.rotateTo c.pub later)
  IO.println s!"    rotating Alice to Carol's key: {errText (applyRotation cs toCarol "" c.pub later |>.map fun _ => ())}"
  check "a rotation to a key pinned for another contact: refused"
    (!isOk (applyRotation cs toCarol "" c.pub later))
  -- Revocation of Alice's current key.
  let rev ← orThrow "revoke" (a2.revoke later RevocationReason.retired [])
  let (cs2, said) ← orThrow "revocation" (applyRevocation cs1 rev)
  IO.println s!"    {said}"
  check "a revocation of Alice's key: she is no longer pinned" (pinnedFprs cs2 == [fingerprint c.pub])
  check "and her contact says why" (((cs2.find? (·.name == "alice")).bind (·.refusal)).any (contains · "revoked"))
  let n3 ← orThrow "rotate" (a2.rotateTo m.pub later)
  check "a revoked key names no successor"
    (contains (errText (applyRotation cs2 n3 "" m.pub later |>.map fun _ => ())) "revoked")
  check "a revocation of nobody's key: refused" (!isOk (applyRevocation cs (← orThrow "revoke" (m.revoke later 2 []))))
  -- D23.
  let compromised ← orThrow "revoke" (a.revoke later RevocationReason.compromised [])
  let (cs3, said) ← orThrow "revocation" (applyRevocation cs1 compromised)
  IO.println s!"    {said}"
  check "D23: the key Alice rotated from, revoked as compromised: her new key is suspended"
    (pinnedFprs cs3 == [fingerprint c.pub] &&
      ((cs3.find? (·.name == "alice")).bind (·.suspended)).isSome)
  let superseded ← orThrow "revoke" (a.revoke later RevocationReason.superseded [])
  let (cs4, _) ← orThrow "revocation" (applyRevocation cs1 superseded)
  check "revoked as superseded: her new key stays" (pinnedFprs cs4 == [fingerprint a2.pub, fingerprint c.pub])
  -- A message from Alice's old key, after her rotation.
  let b ← LeanChat.Test.Unit.KeyGen.bob
  let bobsView := [contactOf "alice" a]
  let w ← orThrow "compose" (compose a b.pub (idOf 1) 0 created (← EncryptionRandomness.generate) (text "old key"))
  let bobsView' ← match applyRotation bobsView n file a2.pub later with
    | .ok (.applied cs' _) => pure cs'
    | _ => throw (IO.userError "rotation not applied")
  match receive b (pinned bobsView') later (fun _ => 0) w with
  | .ok _ => check "a message from Alice's old key after her rotation: refused" false
  | .error r =>
    let why := explainRejection b bobsView' w r
    IO.println s!"    from Alice's old key: {why}"
    check "a message from Alice's old key after her rotation: refused at check 2, with the reason"
      (r.check == 2 && contains why "former key of alice")
  -- Update files.
  check "readUpdate: a notice file" (readUpdate file.toUTF8 matches .ok (.rotation ..))
  check "readUpdate: a certificate" (readUpdate (armorRevocation rev).toUTF8 matches .ok (.revocation _))
  check "readUpdate: a revoked key" (readUpdate (armorKey (a2.pub.addRevocation rev)).toUTF8 matches .ok (.keyBlock _))
  let (cs5, _) ← orThrow "key block" (applyKeyBlock cs1 (a2.pub.addRevocation rev))
  check "a revoked key block applies its revocation" (pinnedFprs cs5 == [fingerprint c.pub])
  -- JSON.
  let withAll := cs3.map fun x => { x with serverName := some x.name }
  let back ← orThrow "parse" (parseContacts (renderContacts withAll))
  check "contacts JSON (v2): former keys, rotation, suspension and server names kept"
    (back.map (fun x => (x.name, x.fingerprint, x.rotatedFrom, x.former.map (·.fingerprint), x.suspended,
        x.serverName)) ==
      withAll.map (fun x => (x.name, x.fingerprint, x.rotatedFrom, x.former.map (·.fingerprint), x.suspended,
        x.serverName)))
  let v1 := (Lean.Json.mkObj [("version", 1), ("contacts", Lean.Json.arr #[Lean.Json.mkObj
    [("name", "alice"), ("fingerprint", hexOf (fingerprint a.pub)), ("key", armorKey a.pub)]])]).pretty
  check "contacts JSON version 1 still reads" ((parseContacts v1).toOption.map (·.length) == some 1)

def serverSuite : Suite := .mk "server-rotation" do
  let a ← alice
  let c ← carol
  let m ← mallory
  let a2 ← freshKey "Alice <alice@example.org>"
  let a3 ← freshKey "Alice <alice@example.org>"
  let reg (name : String) (k : KeyBlock) : Server.Request :=
    { method := "POST", target := "/v1/users", body := jsonBody [("name", name), ("publicKey", armorKey k)] }
  let rot (name text : String) : Server.Request :=
    { method := "POST", target := s!"/v1/users/{name}/rotation", body := jsonBody [("notice", text)] }
  let revq (name text : String) : Server.Request :=
    { method := "POST", target := s!"/v1/users/{name}/revocation", body := jsonBody [("revocation", text)] }
  let good ← orThrow "rotate" (a.rotateTo a2.pub later)
  let byMallory ← orThrow "rotate" (m.rotateTo a2.pub later)
  let toCarol ← orThrow "rotate" (a.rotateTo c.pub later)
  let revOld ← orThrow "revoke" (a.revoke later RevocationReason.superseded [])
  let revNew ← orThrow "revoke" (a2.revoke later RevocationReason.compromised [])
  let revM ← orThrow "revoke" (m.revoke later RevocationReason.compromised [])
  let next ← orThrow "rotate" (a2.rotateTo a3.pub later)
  let (st, rs) := LeanChat.Test.Server.Api.runAll {} [
    reg "alice" a.pub, reg "carol" c.pub,
    rot "alice" (renderNoticeFile byMallory a2.pub),
    rot "alice" (renderNoticeFile toCarol c.pub),
    rot "alice" (renderNoticeFile good a2.pub),
    revq "alice" (armorRevocation revOld),
    revq "alice" (armorRevocation revOld),
    revq "alice" (armorRevocation revM),
    revq "alice" (armorRevocation revNew),
    rot "alice" (renderNoticeFile next a3.pub)]
  checkEq "statuses: register ×2; rotation by Mallory, to Carol's key, Alice's own; revocations: old key, again, Mallory's, new key; rotation from the revoked key"
    (rs.map (·.status)) [201, 201, 400, 409, 201, 201, 409, 400, 201, 409]
  IO.println s!"    a notice signed by Mallory: {errOf (rs.getD 2 (Server.failure 0 ""))}"
  let look := Server.lookup st "alice"
  checkEq "lookup: the name holds the new key"
    ((look.body.getObjValAs? String "fingerprint").toOption) (some (hexOf (fingerprint a2.pub)))
  checkEq "lookup: one rotation notice, two revocations"
    (((look.body.getObjValAs? (Array String) "rotations").toOption.map (·.size)),
     ((look.body.getObjValAs? (Array String) "revocations").toOption.map (·.size))) (some 1, some 2)
  check "the old key's mailbox stays open" (st.owners.contains (hexOf (fingerprint a.pub)))
  let replayed := ({} : Server.State).applyAll st.compacted
  checkEq "compacted and replayed: the same lookup"
    (Server.lookup replayed "alice").body.compress look.body.compress

def cliSuite : Suite := .mk "rotation-cli" do
  let home ← IO.FS.createTempDir
  let file (n : String) : String := (home / n).toString
  let lcOff := LeanChat.Test.Client.Offline.lc home
  try
    for (p, uid) in [("alice", "Alice <alice@example.org>"), ("bob", "Bob <bob@example.org>")] do
      let (c, _, err) ← lcOff p Commands.keygen [uid]
      unless c == 0 do check s!"keygen {p}" false err
    let pa ← Profile.resolve (some home.toString) (some "alice")
    check "keygen wrote revocation.asc" (← pa.revocationPath.pathExists)
    let aliceKey ← pa.loadSecret
    let cert ← IO.FS.readBinFile pa.revocationPath
    check "and it revokes alice's key"
      (match readRevocation cert with
       | .ok sig => (verifyRevocation aliceKey.pub.primary sig).toBool
       | .error _ => false)
    -- Exchange keys.
    for (p, q) in [("alice", "bob"), ("bob", "alice")] do
      discard <| lcOff p Commands.exportKey ["-o", file s!"{p}.asc"]
      let fpr := hexOf (fingerprint (← (← Profile.resolve (some home.toString) (some p)).loadSecret).pub)
      let (c, _, err) ← lcOff q Commands.contact ["add", p, file s!"{p}.asc", "--fingerprint", fpr]
      unless c == 0 do check s!"{q} pins {p}" false err
    discard <| lcOff "alice" Commands.«seal» ["bob", "first", "-o", file "m0.asc"]
    discard <| lcOff "alice" Commands.«seal» ["bob", "sealed before rotating", "-o", file "m1.asc"]
    let (c, out, _) ← lcOff "bob" Commands.«open» [file "m0.asc"]
    check "bob opens alice's first message" (c == 0 && contains out "first") out
    -- Alice rotates.
    let (c, out, err) ← lcOff "alice" Commands.«rotate» ["-o", file "notice.asc"]
    check "alice rotates: a new key, the old one kept" (c == 0 && contains out "new key") (out ++ err)
    check "the old secret key is under former/" ((← pa.loadFormerSecrets).length == 1)
    let (c, _, err) ← lcOff "alice" Commands.«rotate» ["one", "two"]
    check "rotate with two user IDs: usage error" (c == 1) err
    let (c, out, err) ← lcOff "bob" Commands.contact ["import", file "notice.asc"]
    check "bob imports the notice: alice moved" (c == 0 && contains out "alice moved") (out ++ err)
    let (c, out, _) ← lcOff "bob" Commands.contact ["list"]
    check "contact list: alice pinned by rotation" (c == 0 && contains out "pinned by rotation") out
    discard <| lcOff "alice" Commands.«seal» ["bob", "from my new key", "-o", file "m2.asc"]
    let (c, out, err) ← lcOff "bob" Commands.«open» [file "m2.asc"]
    check "alice's first message with her new key (number 1 again): accepted"
      (c == 0 && contains out "from my new key") (out ++ err)
    let (c, _, err) ← lcOff "bob" Commands.«open» [file "m1.asc"]
    check "a message sealed with alice's old key: refused, with the reason"
      (c == 1 && contains err "former key of alice") err
    -- Alice revokes.
    let (c, out, err) ← lcOff "alice" Commands.«revoke» ["--reason", "retired", "-o", file "rev.asc"]
    check "alice revokes her key" (c == 0 && contains out "revoked") (out ++ err)
    let (c, _, err) ← lcOff "alice" Commands.«seal» ["bob", "after revoking", "-o", file "m3.asc"]
    check "alice cannot send with a revoked key" (c == 1 && contains err "revoked") err
    let (c, out, err) ← lcOff "bob" Commands.contact ["import", file "rev.asc"]
    check "bob imports the revocation" (c == 0 && contains out "revoked") (out ++ err)
    let (c, _, err) ← lcOff "bob" Commands.«seal» ["alice", "hello?", "-o", file "m4.asc"]
    check "bob cannot send to alice's revoked key" (c == 1 && contains err "revoked") err
    let (c, out, _) ← lcOff "bob" Commands.contact ["list"]
    check "contact list: alice NOT USED" (c == 0 && contains out "NOT USED") out
    let (c, _, err) ← lcOff "alice" Commands.«rotate» []
    check "a revoked key cannot rotate" (c == 1) err
  finally
    IO.FS.removeDirAll home

def onlineSuite : Suite := .mk "rotation-online" do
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
    discard <| lc home "bob" Commands.send ["alice", "to your old key"]
    -- Alice rotates; the notice is published.
    let (c, out, err) ← lc home "alice" Commands.«rotate» []
    check "alice rotates: the notice is published" (c == 0 && contains out "published the rotation notice")
      (out ++ err)
    let (c, out, err) ← lc home "alice" Commands.inbox []
    check "alice's inbox reads her former key's mailbox" (c == 0 && contains out "to your old key") (out ++ err)
    let (c, out, err) ← lc home "alice" Commands.send ["bob", "from my new key"]
    check "alice sends with her new key" (c == 0) (out ++ err)
    let (c, out, err) ← lc home "bob" Commands.inbox []
    check "bob's inbox: alice moved, and her message is delivered"
      (c == 0 && contains out "alice moved" && contains out "from my new key") (out ++ err)
    -- Alice revokes; Bob's next send finds it.
    let (c, out, err) ← lc home "alice" Commands.«revoke» []
    check "alice revokes: published" (c == 0 && contains out "published the revocation") (out ++ err)
    let (c, out, err) ← lc home "bob" Commands.send ["alice", "are you there?"]
    check "bob's send finds the revocation and refuses" (c == 1 && contains out "revoked" && contains err "revoked")
      (out ++ err)
  finally
    IO.FS.removeDirAll home
    Std.Async.Async.block server.shutdown

end LeanChat.Test.Client.Rotation
