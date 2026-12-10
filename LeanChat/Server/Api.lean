import Lean.Data.Json
import Std.Data.HashMap
import LeanChat.OpenPGP.KeyFile
import LeanChat.OpenPGP.KeyCheck
import LeanChat.OpenPGP.Message
import LeanChat.Protocol.Concrete
import LeanChat.Protocol.Rotation
import LeanChat.Protocol.Access
import LeanChat.Version

/-!
# The server's API, as a pure function (`docs/PLAN.md` §2.1)

The server is a key directory and a mailbox relay. It is **untrusted**: the security argument treats it
as part of the attacker, so nothing here is relied on for confidentiality or authenticity. Clients pin
keys by fingerprint and check every message themselves (`Protocol.Core.receive`). What the server
checks is hygiene: well-formed names, keys, fingerprints and messages, and size limits.

| Method | Path                                   | Body                  | Result                                   |
|--------|----------------------------------------|-----------------------|------------------------------------------|
| `GET`  | `/v1/health`                           |                       | `200 {status, version}`                  |
| `POST` | `/v1/users`                            | `{name, publicKey}`   | `201 {name, fingerprint}`; `409` if taken |
| `GET`  | `/v1/users/{name}`                     |                       | `200 {name, fingerprint, publicKey, rotations, revocations}` |
| `POST` | `/v1/users/{name}/rotation`            | `{notice}`            | `201 {fingerprint}`                      |
| `POST` | `/v1/users/{name}/revocation`          | `{revocation}`        | `201 {fingerprint}`                      |
| `POST` | `/v1/mailbox/{fpr}`                    | `{message}`           | `201 {id}`; `507` if the mailbox is full |
| `POST` | `/v1/mailbox/{fpr}/challenge`          |                       | `201 {nonce, expires}`                   |
| `POST` | `/v1/mailbox/{fpr}/read`               | `{access, after, limit}` | `200 {messages: [{id, message}], next}` |
| `POST` | `/v1/mailbox/{fpr}/delete`             | `{access, upto}`      | `200 {deleted}`                          |

Errors are `{error}` with status 400 (malformed), 401 (no valid access signature), 404 (unknown),
405 (wrong method), 409 (name or key already registered), 413 (too large), 429 (too many open
challenges) or 507 (mailbox full); `Server.Http` adds 500 when the log cannot be written. `fpr` is a
lean-chat fingerprint in hex; keys and messages are armored. A `GET` of a mailbox, as clients before
Stage 49 made, is answered `401` with a request to upgrade.

**Mailbox access** (Stage 49, `docs/PLAN.md` D30, red-team F4a, F4b). Posting stays anonymous:
anyone may post a well-formed message to a registered key's mailbox. **Reading and deleting need the
mailbox key**: the client asks for a challenge (a fresh 16-byte nonce, valid `challengeTtl` seconds),
and sends an access signature (`Protocol.Access`) by the mailbox's key over the nonce, the mailbox
and the action; each challenge is used once. A read returns messages after `after`; a delete removes
the messages with id at most `upto` (the client deletes what it has saved). **Nothing is evicted**:
a full mailbox (`maxMailbox` messages) refuses new posts with `507`, and the sender's client keeps
the message in its outbox. **Ids are per mailbox**, so they say nothing about other mailboxes' traffic.

**Limits** (Stage 19). A key is registered under one name, and a name holds one key. Messages are
accepted only for registered keys, so mailboxes are as many as users. A mailbox holds at most
`maxMailbox` messages (Stage 49: then it refuses new ones), and at most `maxChallenges` open
challenges.

**Rotation and revocation** (Stage 42, `docs/PLAN.md` §10.4). A user's key can name its successor
(`POST …/rotation`, a rotation notice file): the name then holds the new key, and the old key's
mailbox stays open for messages in flight. A key the name holds or held can be revoked (`POST
…/revocation`, a revocation certificate). The server checks both (the notice is signed by the
name's current, unrevoked key and the new key is usable and not registered; the revocation verifies
under one of the name's keys) and serves them with the user (`rotations`, oldest first;
`revocations`). It cannot forge them, only withhold them; clients check them again.

**Events.** `handle` decides the response and the change, an `Event`; `State.apply` makes the change.
`route` is the two together, and `Server.Store` writes each event to the log before applying it, so
replaying the log rebuilds the state (`route_log`).

`route` is the whole API; `Server.Http` runs it behind `Std.Http.Server`. Proved: `fetch_store`, a
message stored in a mailbox is in the next fetch from it, from any earlier id, if the page is large
enough; `route_log`, the state after a request is the replay of the log with the request's event.
Stage 49, what an honest server adds (no assumption):
* `read_authorized`, `delete_authorized`: a successful read or delete carries an access signature
  that verifies under the mailbox's own key, for that mailbox and action, over a challenge the server
  issued for that mailbox, still open and unexpired (`authorize_ok`); the challenge is then used
  (`read_single_use`);
* `stored_until_deleted`: a message stays in its mailbox through every request, except a delete
  authorized by the mailbox key up to its id: nothing is evicted;
* `read_isolated`, `stored_other`: what a read of a mailbox returns depends only on that mailbox,
  its key and its challenges; a post to another mailbox changes none of them (ids are per mailbox).
-/

namespace LeanChat.Server

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-- A registered user. -/
structure User where
  name : String
  fingerprint : List UInt8
  /-- The key, re-armored from the parsed packets. -/
  publicKey : String
  deriving Repr, Inhabited

structure Stored where
  id : Nat
  /-- The message, re-armored from its bytes. -/
  message : String
  deriving Repr, Inhabited, DecidableEq

structure Limits where
  /-- Largest message (binary, before armor). -/
  maxMessageBytes : Nat := 1024 * 1024
  defaultPage : Nat := 50
  maxPage : Nat := 500
  /-- Messages a mailbox holds; when full, new posts are refused (507, Stage 49). At least 1. -/
  maxMailbox : Nat := 10000
  /-- How long a challenge stays valid, in seconds. -/
  challengeTtl : Nat := 300
  /-- Open challenges per mailbox. -/
  maxChallenges : Nat := 8

/-- An open challenge: the mailbox it was issued for, and until when it is valid. -/
structure Challenge where
  box : String
  expires : Nat
  deriving Repr, Inhabited

/-- A change to the state; what the server's log records. -/
inductive Event where
  | registered (u : User)
  | stored (box : String) (m : Stored)
  /-- The name's key named its successor in `notice` (a rotation notice file); `u` holds the new key. -/
  | rotated (name : String) (notice : String) (u : User)
  /-- The key with fingerprint `fpr` (lower-case hex) was revoked by `revocation` (armored). -/
  | revoked (fpr : String) (revocation : String)
  /-- A challenge `nonce` (hex) for `box`, issued at `now`, valid until `expires`; expired ones are
      forgotten. -/
  | challenged (box nonce : String) (now expires : Nat)
  /-- An authorized read used the challenge `nonce`. -/
  | read (nonce : String)
  /-- An authorized delete used the challenge `nonce` and removed `box`'s messages with id ≤ `upto`. -/
  | deleted (box nonce : String) (upto : Nat)
  /-- `box`'s next id is at least `next` (written by compaction, so ids never repeat). -/
  | idsFrom (box : String) (next : Nat)
  deriving Repr, Inhabited

/-- The events the log keeps: challenges and reads are not kept (a restart closes open challenges). -/
def Event.durable : Event → Bool
  | .challenged .. | .read _ => false
  | _ => true

structure State where
  users : Std.HashMap String User := {}
  /-- The name each registered key is registered under, by fingerprint (lower-case hex): every key a
      name has held. -/
  owners : Std.HashMap String String := {}
  /-- Every key registered or rotated to, armored, by fingerprint (lower-case hex). -/
  keys : Std.HashMap String String := {}
  /-- Each name's rotation notices, oldest first. -/
  notices : Std.HashMap String (Array String) := {}
  /-- Revocations, by the fingerprint of the key they revoke (lower-case hex). -/
  revocations : Std.HashMap String String := {}
  /-- The events about users and keys, in order: what compaction keeps of them. -/
  keyEvents : Array Event := #[]
  /-- Mailboxes by recipient fingerprint (lower-case hex), oldest first. -/
  mailboxes : Std.HashMap String (Array Stored) := {}
  /-- Each mailbox's next message id (Stage 49: ids are per mailbox); absent means 1. -/
  nextIds : Std.HashMap String Nat := {}
  /-- Open challenges, by nonce (lower-case hex). -/
  challenges : Std.HashMap String Challenge := {}
  limits : Limits := {}

/-- The id the next message stored in `box` gets. -/
def State.nextIdOf (st : State) (box : String) : Nat := st.nextIds.getD box 1

/-- The messages of `box`, oldest first. -/
def State.mailbox (st : State) (box : String) : Array Stored := st.mailboxes.getD box #[]

/-- When the challenge `nonce` for `box` expires, if it is open and for `box`. -/
def State.challengeFor (st : State) (box nonce : String) : Option Nat :=
  match st.challenges.get? nonce with
  | some c => if c.box = box then some c.expires else none
  | none => none

def State.apply (st : State) (e : Event) : State :=
  match e with
  | .registered u =>
    { st with users := st.users.insert u.name u, owners := st.owners.insert (hexOf u.fingerprint) u.name,
              keys := st.keys.insert (hexOf u.fingerprint) u.publicKey, keyEvents := st.keyEvents.push e }
  | .rotated name notice u =>
    { st with users := st.users.insert name u, owners := st.owners.insert (hexOf u.fingerprint) name,
              keys := st.keys.insert (hexOf u.fingerprint) u.publicKey,
              notices := st.notices.insert name ((st.notices.getD name #[]).push notice),
              keyEvents := st.keyEvents.push e }
  | .revoked fpr revocation =>
    { st with revocations := st.revocations.insert fpr revocation, keyEvents := st.keyEvents.push e }
  | .stored box m =>
    { st with mailboxes := st.mailboxes.insert box ((st.mailboxes.getD box #[]).push m),
              nextIds := st.nextIds.insert box (max (st.nextIdOf box) (m.id + 1)) }
  | .challenged box nonce now expires =>
    { st with challenges := (st.challenges.filter fun _ c => decide (now ≤ c.expires)).insert nonce ⟨box, expires⟩ }
  | .read nonce => { st with challenges := st.challenges.erase nonce }
  | .deleted box nonce upto =>
    { st with challenges := st.challenges.erase nonce,
              mailboxes := st.mailboxes.insert box ((st.mailboxes.getD box #[]).filter (·.id > upto)) }
  | .idsFrom box next => { st with nextIds := st.nextIds.insert box (max (st.nextIdOf box) next) }

def State.applyAll (st : State) (es : List Event) : State := es.foldl State.apply st

/-- A request, reduced to what the API looks at. -/
structure Request where
  method : String
  /-- The request target: path and query, e.g. `/v1/mailbox/ab…?after=3`. -/
  target : String
  body : String := ""
  /-- 16 fresh random bytes, for a challenge's nonce (`Server.Http` draws them for each request). -/
  fresh : List UInt8 := []
  deriving Repr

structure Response where
  status : Nat
  body : Lean.Json

def ok (j : Lean.Json) : Response := ⟨200, j⟩
def created (j : Lean.Json) : Response := ⟨201, j⟩
def failure (status : Nat) (msg : String) : Response := ⟨status, Lean.Json.mkObj [("error", msg)]⟩

/-- Split a request target into path segments and query parameters. Only the characters the API
    uses are allowed: no percent-encoding. -/
def splitTarget (target : String) : Option (List String × List (String × String)) := do
  let (path, query) := match target.splitOn "?" with
    | [p] => (p, "")
    | [p, q] => (p, q)
    | _ => ("", "")
  unless path.startsWith "/" do none
  let ok (c : Char) := c.isAlphanum || c == '.' || c == '_' || c == '-'
  let segs := (path.splitOn "/").drop 1
  unless segs.all (·.all ok) do none
  let params ← (query.splitOn "&" |>.filter (· ≠ "")).mapM fun kv =>
    match kv.splitOn "=" with
    | [k, v] => if k.all ok && v.all ok then some (k, v) else none
    | _ => none
  return (segs, params)

/-- A mailbox name: a lean-chat fingerprint, as lower-case hex. -/
def mailboxKey (s : String) : Option String :=
  if s.length = 64 then (parseFingerprint s).map hexOf else none

def json? (body : String) : Except String Lean.Json :=
  (Lean.Json.parse body).mapError fun e => s!"the body is not JSON: {e}"

/-! ## Operations -/

def register (now : Nat) (st : State) (body : String) : Option Event × Response :=
  match (do
      let j ← json? body
      let name ← j.getObjValAs? String "name"
      let key ← j.getObjValAs? String "publicKey"
      pure (name, key) : Except String (String × String)) with
  | .error e => (none, failure 400 e)
  | .ok (name, keyText) =>
    if !profileNameOk name then (none, failure 400 "invalid name (letters, digits, '.', '_', '-'; at most 64)")
    else if st.users.contains name then (none, failure 409 s!"the name '{name}' is taken")
    else match readKeyBlock (Bytes.ofString keyText) with
      | .error e => (none, failure 400 s!"not a public key: {e}")
      | .ok b =>
        match checkKey b now with
        | .error e => (none, failure 400 s!"the key cannot be used: {e}")
        | .ok _ =>
          let u : User := { name, fingerprint := fingerprint b, publicKey := armorKey b }
          match st.owners.get? (hexOf u.fingerprint) with
          | some other => (none, failure 409 s!"this key is already registered, as '{other}'")
          | none =>
            (some (.registered u),
             created (Lean.Json.mkObj [("name", name), ("fingerprint", hexOf u.fingerprint)]))

/-- The fingerprints of the keys `name` holds or held. -/
def State.keysOf (st : State) (name : String) : List String :=
  (st.owners.toList.filter (·.2 == name)).map (·.1)

def lookup (st : State) (name : String) : Response :=
  match st.users.get? name with
  | some u =>
    let revs := (st.keysOf name).filterMap st.revocations.get?
    ok (Lean.Json.mkObj [("name", u.name), ("fingerprint", hexOf u.fingerprint), ("publicKey", u.publicKey),
      ("rotations", Lean.toJson (st.notices.getD name #[])), ("revocations", Lean.toJson revs.toArray)])
  | none => failure 404 s!"no user named '{name}'"

/-- A rotation of `name`'s key, by a notice file. -/
def rotate (now : Nat) (st : State) (name : String) (body : String) : Option Event × Response :=
  match st.users.get? name with
  | none => (none, failure 404 s!"no user named '{name}'")
  | some u =>
    match (do
        let text ← (json? body >>= (·.getObjValAs? String "notice")).mapError (400, ·)
        if st.revocations.contains (hexOf u.fingerprint) then
          throw (409, s!"the key of '{name}' is revoked: a revoked key names no successor")
        let old ← (readKeyBlock (Bytes.ofString u.publicKey)).mapError (500, ·)
        let (notice, newKey) ← (readNoticeFile text).mapError (400, ·)
        discard <| (verifyRotation old newKey notice).mapError (400, ·)
        discard <| (checkKey newKey now).mapError fun e => (400, s!"the new key cannot be used: {e}")
        let fpr := fingerprint newKey
        if let some other := st.owners.get? (hexOf fpr) then
          throw (409, s!"the new key is already registered, as '{other}'")
        return (text, ({ name, fingerprint := fpr, publicKey := armorKey newKey } : User))
        : Except (Nat × String) (String × User)) with
    | .error (status, e) => (none, failure status e)
    | .ok (text, u') =>
      (some (.rotated name text u'), created (Lean.Json.mkObj [("fingerprint", hexOf u'.fingerprint)]))

/-- A revocation of one of the keys `name` holds or held. -/
def revoke (st : State) (name : String) (body : String) : Option Event × Response :=
  if !st.users.contains name then (none, failure 404 s!"no user named '{name}'")
  else
    match (do
        let text ← (json? body >>= (·.getObjValAs? String "revocation")).mapError (400, ·)
        let sig ← (readRevocation text.toUTF8).mapError (400, ·)
        let revoked := (st.keysOf name).filter fun f =>
          match st.keys.get? f >>= fun k => (readKeyBlock (Bytes.ofString k)).toOption with
          | some k => (verifyRevocation k.primary sig).toBool
          | none => false
        let some f := revoked.head?
          | throw (400, s!"the revocation does not revoke a key '{name}' holds or held")
        if st.revocations.contains f then throw (409, "this key is already revoked")
        return (f, armorRevocation sig)
        : Except (Nat × String) (String × String)) with
    | .error (status, e) => (none, failure status e)
    | .ok (f, text) => (some (.revoked f text), created (Lean.Json.mkObj [("fingerprint", f)]))

/-- Check that `text` is an armored lean-chat message; return it re-armored. -/
def checkMessage (limits : Limits) (text : String) : Except (Nat × String) String := do
  let blk ← (Armor.decode text).mapError fun e => (400, s!"not an armored message: {e}")
  unless blk.kind == .message do throw (400, "not an armored OpenPGP message")
  if blk.data.size > limits.maxMessageBytes then
    throw (413, s!"the message is larger than {limits.maxMessageBytes} bytes")
  discard <| (parseMessage (Bytes.toList blk.data)).mapError fun e => (400, s!"not a lean-chat message: {e}")
  return Armor.encode { kind := .message, data := blk.data }

/-- Store a checked message in a mailbox. -/
def store (st : State) (box : String) (message : String) : State × Nat :=
  (st.apply (.stored box ⟨st.nextIdOf box, message⟩), st.nextIdOf box)

def post (st : State) (box : String) (body : String) : Option Event × Response :=
  if !st.owners.contains box then (none, failure 404 "no registered user has the key with this fingerprint")
  else if st.limits.maxMailbox ≤ (st.mailbox box).size then
    (none, failure 507 s!"the mailbox is full ({st.limits.maxMailbox} messages its owner has not read); the message is not stored")
  else match (do
      let j ← (json? body).mapError (400, ·)
      let text ← (j.getObjValAs? String "message").mapError (400, ·)
      checkMessage st.limits text : Except (Nat × String) String) with
  | .error (status, e) => (none, failure status e)
  | .ok message =>
    (some (.stored box ⟨st.nextIdOf box, message⟩), created (Lean.Json.mkObj [("id", st.nextIdOf box)]))

/-- The messages of a mailbox after `after`, at most `limit`. -/
def fetch (st : State) (box : String) (after limit : Nat) : List Stored :=
  ((st.mailbox box).toList.filter (·.id > after)).take limit

/-- A page of `box` after `after`, at most `limit`. -/
def fetchResponse (st : State) (box : String) (after limit : Nat) : Response :=
  if limit = 0 ∨ limit > st.limits.maxPage then
    failure 400 s!"limit must be between 1 and {st.limits.maxPage}"
  else
    let msgs := fetch st box after limit
    let next := (msgs.getLast?.map (·.id)).getD after
    ok (Lean.Json.mkObj [
      ("messages", Lean.Json.arr (msgs.map fun m => Lean.Json.mkObj [("id", m.id), ("message", m.message)]).toArray),
      ("next", next)])

/-! ## Mailbox access (Stage 49) -/

/-- Open challenges for `box`. -/
def State.openChallenges (st : State) (box : String) (now : Nat) : Nat :=
  st.challenges.fold (fun n _ c => if c.box = box ∧ now ≤ c.expires then n + 1 else n) 0

/-- Issue a challenge for `box`, with the request's fresh bytes as its nonce. -/
def challenge (now : Nat) (st : State) (box : String) (fresh : List UInt8) : Option Event × Response :=
  if !st.owners.contains box then (none, failure 404 "no registered user has the key with this fingerprint")
  else if fresh.length ≠ 16 then (none, failure 500 "no fresh randomness for a challenge")
  else if st.limits.maxChallenges ≤ st.openChallenges box now then
    (none, failure 429 "too many open challenges for this mailbox; try again later")
  else
    let nonce := hexOf fresh
    let expires := now + st.limits.challengeTtl
    (some (.challenged box nonce now expires),
     created (Lean.Json.mkObj [("nonce", nonce), ("expires", expires)]))

/-- **The access check**: `accessHex` is an access signature (hex of the signed message) by `box`'s
    own key, for `box` and `action`, over a challenge issued for `box` that is open and unexpired at
    `now`. The challenge's nonce (hex), to use it up. -/
def authorize (now : Nat) (st : State) (box : String) (action : AccessAction) (accessHex : String) :
    Except (Nat × String) String :=
  match st.keys.get? box with
  | none => .error (404, "no registered user has the key with this fingerprint")
  | some keyText =>
    match readKeyBlock (Bytes.ofString keyText) with
    | .error e => .error (500, s!"the mailbox key cannot be read: {e}")
    | .ok key =>
      match Hex.decode accessHex with
      | none => .error (400, "access: not hex")
      | some bytes =>
        match readSignedMessage (Bytes.toList bytes) with
        | .error e => .error (401, s!"access: not a signed message: {e}")
        | .ok sm =>
          match verifyAccess key sm with
          | .error e => .error (401, s!"access: {e}")
          | .ok a =>
            if hexOf a.mailbox ≠ box then .error (401, "access: the signature is for another mailbox")
            else if a.action ≠ action then .error (401, "access: the signature is for another action")
            else
              match st.challengeFor box (hexOf a.nonce) with
              | none => .error (401, "access: the challenge is unknown, used, or for another mailbox")
              | some exp =>
                if now > exp then .error (401, "access: the challenge has expired")
                else .ok (hexOf a.nonce)

/-- The `access` field of a request body. -/
def accessField (body : String) : Except String String :=
  json? body >>= (·.getObjValAs? String "access")

/-- A number field of a body, with a default. -/
def natField (body : String) (k : String) (default : Nat) : Option Nat :=
  match json? body with
  | .ok j => match j.getObjVal? k with
    | .ok v => v.getNat?.toOption
    | .error _ => some default
  | .error _ => none

/-- An authorized read of `box`: a page after `after`, at most `limit`; the challenge is used. -/
def readMailbox (now : Nat) (st : State) (box : String) (body : String) : Option Event × Response :=
  match accessField body with
  | .error e => (none, failure 400 e)
  | .ok accessHex =>
    match authorize now st box .read accessHex with
    | .error (status, e) => (none, failure status e)
    | .ok nonce =>
      match natField body "after" 0, natField body "limit" st.limits.defaultPage with
      | some after, some limit =>
        let r := fetchResponse st box after limit
        if r.status = 200 then (some (.read nonce), r) else (none, r)
      | _, _ => (none, failure 400 "after and limit must be numbers")

/-- An authorized delete of `box`'s messages with id at most `upto`; the challenge is used. -/
def deleteMailbox (now : Nat) (st : State) (box : String) (body : String) : Option Event × Response :=
  match accessField body with
  | .error e => (none, failure 400 e)
  | .ok accessHex =>
    match natField body "upto" 0 with
    | none => (none, failure 400 "upto must be a number")
    | some upto =>
      match authorize now st box (.delete upto) accessHex with
      | .error (status, e) => (none, failure status e)
      | .ok nonce =>
        let n := ((st.mailbox box).toList.filter (·.id ≤ upto)).length
        (some (.deleted box nonce upto), ok (Lean.Json.mkObj [("deleted", n)]))

/-- What a client from before Stage 49 gets for a mailbox read. -/
def upgradeNeeded : Response :=
  failure 401 "reading a mailbox needs its owner's signature since lean-chat Stage 49 (POST …/challenge, then …/read): upgrade lean-chat"

/-- The whole API: the response to a request, and the change it makes. `now` is the current time
    (for checking keys). -/
def handle (now : Nat) (st : State) (req : Request) : Option Event × Response :=
  match splitTarget req.target with
  | none => (none, failure 400 "malformed request target")
  | some (segs, _params) =>
    match req.method, segs with
    | "GET", ["v1", "health"] => (none, ok (Lean.Json.mkObj [("status", "ok"), ("version", LeanChat.version)]))
    | "POST", ["v1", "users"] => register now st req.body
    | "GET", ["v1", "users", name] => (none, lookup st name)
    | "POST", ["v1", "users", name, "rotation"] => rotate now st name req.body
    | "POST", ["v1", "users", name, "revocation"] => revoke st name req.body
    | "POST", ["v1", "mailbox", f] =>
      match mailboxKey f with
      | some box => post st box req.body
      | none => (none, failure 400 "a mailbox is named by a lean-chat fingerprint (64 hex digits)")
    | "GET", ["v1", "mailbox", _] => (none, upgradeNeeded)
    | "POST", ["v1", "mailbox", f, "challenge"] =>
      match mailboxKey f with
      | some box => challenge now st box req.fresh
      | none => (none, failure 400 "a mailbox is named by a lean-chat fingerprint (64 hex digits)")
    | "POST", ["v1", "mailbox", f, "read"] =>
      match mailboxKey f with
      | some box => readMailbox now st box req.body
      | none => (none, failure 400 "a mailbox is named by a lean-chat fingerprint (64 hex digits)")
    | "POST", ["v1", "mailbox", f, "delete"] =>
      match mailboxKey f with
      | some box => deleteMailbox now st box req.body
      | none => (none, failure 400 "a mailbox is named by a lean-chat fingerprint (64 hex digits)")
    | _, ["v1", "health"] | _, ["v1", "users"] | _, ["v1", "users", _] | _, ["v1", "mailbox", _]
    | _, ["v1", "users", _, "rotation"] | _, ["v1", "users", _, "revocation"]
    | _, ["v1", "mailbox", _, "challenge"] | _, ["v1", "mailbox", _, "read"] | _, ["v1", "mailbox", _, "delete"] =>
      (none, failure 405 s!"method {req.method} is not allowed here")
    | _, _ => (none, failure 404 "no such endpoint")

/-- `handle`, with its change applied. -/
def route (now : Nat) (st : State) (req : Request) : State × Response :=
  let (e, r) := handle now st req
  (st.applyAll e.toList, r)

/-! ## Proofs -/

/-- A message stored in a mailbox is in the next fetch from it, from any earlier id. -/
theorem fetch_store (st : State) (box message : String) (after : Nat) (hafter : after < st.nextIdOf box)
    (limit : Nat) (hlimit : (st.mailbox box).size < limit) :
    ⟨st.nextIdOf box, message⟩ ∈ fetch (store st box message).1 box after limit := by
  simp only [fetch, store, State.apply, State.mailbox, Std.HashMap.getD_insert_self]
  rw [List.take_of_length_le (Nat.le_trans (List.length_filter_le _ _) (by simp [State.mailbox] at hlimit ⊢; omega))]
  simp only [List.mem_filter, Array.toList_push, List.mem_append, List.mem_singleton, or_true, true_and,
    gt_iff_lt, decide_eq_true_eq]
  exact hafter

/-! ### What an honest server adds (Stage 49) -/

/-- **The access check, unfolded**: an authorized request carries a signed message that is an access
    signature by `box`'s own registered key (`verifyAccess`), for `box` and the action, over a
    challenge issued for `box` and open and unexpired at `now`. -/
theorem authorize_ok {now : Nat} {st : State} {box : String} {action : AccessAction} {accessHex nonce : String}
    (h : authorize now st box action accessHex = .ok nonce) :
    ∃ keyText key bytes sm a exp, st.keys.get? box = some keyText ∧
      readKeyBlock (Bytes.ofString keyText) = .ok key ∧ Hex.decode accessHex = some bytes ∧
      readSignedMessage (Bytes.toList bytes) = .ok sm ∧ verifyAccess key sm = .ok a ∧
      hexOf a.mailbox = box ∧ a.action = action ∧ nonce = hexOf a.nonce ∧
      st.challengeFor box nonce = some exp ∧ now ≤ exp := by
  unfold authorize at h
  split at h
  · cases h
  · rename_i keyText hk
    split at h
    · cases h
    · rename_i key hkey
      split at h
      · cases h
      · rename_i bytes hb
        split at h
        · cases h
        · rename_i sm hsm
          split at h
          · cases h
          · rename_i a ha
            split at h
            · cases h
            · rename_i hbox
              split at h
              · cases h
              · rename_i hact
                split at h
                · cases h
                · rename_i exp hexp
                  split at h
                  · cases h
                  · rename_i hnow
                    cases h
                    exact ⟨keyText, key, bytes, sm, a, exp, hk, hkey, hb, hsm, ha, Classical.not_not.mp hbox,
                      Classical.not_not.mp hact, rfl, hexp, Nat.not_lt.mp hnow⟩

/-- The access check never fails with a success status. -/
theorem authorize_error_status {now : Nat} {st : State} {box : String} {action : AccessAction}
    {accessHex : String} {s : Nat} {e : String} (h : authorize now st box action accessHex = .error (s, e)) :
    s ≠ 200 := by
  unfold authorize at h
  repeat' (split at h)
  all_goals (cases h <;> decide)

/-- **A read needs the mailbox key** (red-team F4b): a successful read of `box` carries an access
    signature for it, accepted by the access check, and uses its challenge. -/
theorem read_authorized {now : Nat} {st : State} {box body : String}
    (h : (readMailbox now st box body).2.status = 200) :
    ∃ accessHex nonce, accessField body = .ok accessHex ∧ authorize now st box .read accessHex = .ok nonce ∧
      (readMailbox now st box body).1 = some (.read nonce) := by
  unfold readMailbox at h ⊢
  cases hacc : accessField body with
  | error e => simp [hacc, failure] at h
  | ok accessHex =>
    cases hauth : authorize now st box .read accessHex with
    | error se =>
      obtain ⟨s, e⟩ := se
      simp only [hacc, hauth, failure] at h
      exact absurd h (authorize_error_status hauth)
    | ok nonce =>
      refine ⟨accessHex, nonce, rfl, hauth, ?_⟩
      simp only [hacc, hauth] at h ⊢
      cases ha : natField body "after" 0 <;> cases hl : natField body "limit" st.limits.defaultPage <;>
        simp only [ha, hl, failure] at h ⊢
      · simp at h
      · simp at h
      · simp at h
      · split
        · rfl
        · rename_i hne; split at h <;> simp_all

/-- **A delete needs the mailbox key** (red-team F4a): a delete event comes only from an access
    signature for that mailbox and that `upto`, accepted by the access check. -/
theorem delete_authorized {now : Nat} {st : State} {box body box' nonce : String} {upto : Nat}
    (h : (deleteMailbox now st box body).1 = some (.deleted box' nonce upto)) :
    box' = box ∧ ∃ accessHex, accessField body = .ok accessHex ∧
      authorize now st box (.delete upto) accessHex = .ok nonce := by
  unfold deleteMailbox at h
  split at h
  · cases h
  · rename_i accessHex hacc
    split at h
    · cases h
    · rename_i upto' hu
      split at h
      · cases h
      · rename_i nonce' hauth
        simp only [Option.some.injEq, Event.deleted.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, accessHex, hacc, hauth⟩

/-- **A challenge is used once**: after the read that used it, it is no longer open. -/
theorem read_single_use (st : State) (box nonce : String) : (st.apply (.read nonce)).challengeFor box nonce = none := by
  simp [State.apply, State.challengeFor]

/-- The only events `handle` makes that remove messages are authorized deletes. -/
theorem handle_deleted {now : Nat} {st : State} {req : Request} {box nonce : String} {upto : Nat}
    (h : (handle now st req).1 = some (.deleted box nonce upto)) :
    ∃ accessHex, accessField req.body = .ok accessHex ∧ authorize now st box (.delete upto) accessHex = .ok nonce := by
  have hreg : ∀ b, (register now st b).1 ≠ some (.deleted box nonce upto) := by
    intro b hr; unfold register at hr
    repeat (first | (split at hr <;> try cases hr) | cases hr | (simp only at hr))
  have hrot : ∀ n b, (rotate now st n b).1 ≠ some (.deleted box nonce upto) := by
    intro n b hr; unfold rotate at hr
    repeat (first | (split at hr <;> try cases hr) | cases hr | (simp only at hr))
  have hrev : ∀ n b, (revoke st n b).1 ≠ some (.deleted box nonce upto) := by
    intro n b hr; unfold revoke at hr
    repeat (first | (split at hr <;> try cases hr) | cases hr | (simp only at hr))
  have hpost : ∀ x b, (post st x b).1 ≠ some (.deleted box nonce upto) := by
    intro x b hr; unfold post at hr
    repeat (first | (split at hr <;> try cases hr) | cases hr | (simp only at hr))
  have hch : ∀ x f, (challenge now st x f).1 ≠ some (.deleted box nonce upto) := by
    intro x f hr; unfold challenge at hr
    repeat (first | (split at hr <;> try cases hr) | cases hr | (simp only at hr))
  have hread : ∀ x b, (readMailbox now st x b).1 ≠ some (.deleted box nonce upto) := by
    intro x b hr; unfold readMailbox at hr
    repeat (first | (split at hr <;> try cases hr) | cases hr | (simp only at hr))
  unfold handle at h
  repeat (first
    | exact absurd h (hreg _) | exact absurd h (hrot _ _) | exact absurd h (hrev _ _)
    | exact absurd h (hpost _ _) | exact absurd h (hch _ _) | exact absurd h (hread _ _)
    | (obtain ⟨rfl, hd⟩ := delete_authorized h; exact hd)
    | (split at h <;> try cases h))

/-- **Nothing is evicted** (red-team F4a): a message in a mailbox is still there after any event,
    unless the event is a delete of that mailbox up to the message's id or beyond. With
    `handle_deleted`, such a delete is authorized by the mailbox key. -/
theorem stored_until_deleted {st : State} {box : String} {m : Stored} (hm : m ∈ (st.mailbox box).toList)
    (e : Event) (he : ∀ nonce upto, e = .deleted box nonce upto → upto < m.id) :
    m ∈ ((st.apply e).mailbox box).toList := by
  cases e with
  | stored box' m' =>
    simp only [State.apply, State.mailbox, Std.HashMap.getD_insert]
    split
    · rename_i hb
      simp only [beq_iff_eq] at hb
      subst hb
      simp only [State.mailbox] at hm
      simp [hm]
    · exact hm
  | deleted box' nonce upto =>
    simp only [State.apply, State.mailbox, Std.HashMap.getD_insert]
    split
    · rename_i hb
      simp only [beq_iff_eq] at hb
      subst hb
      have := he nonce upto rfl
      simp only [State.mailbox] at hm
      simp [hm, this]
    · exact hm
  | _ => exact hm

/-- **A post to another mailbox changes nothing a read of `box` shows** (ids are per mailbox). -/
theorem stored_other (st : State) {box box' : String} (hb : box' ≠ box) (m : Stored) :
    (st.apply (.stored box' m)).mailbox box = st.mailbox box ∧
      (st.apply (.stored box' m)).keys.get? box = st.keys.get? box ∧
      (∀ n, (st.apply (.stored box' m)).challengeFor box n = st.challengeFor box n) := by
  have : (box' == box) = false := by simpa using hb
  refine ⟨?_, rfl, fun _ => rfl⟩
  simp [State.apply, State.mailbox, Std.HashMap.getD_insert, this]

/-- **A read shows only its own mailbox** (red-team F4b): the answer to a read of `box` is the same
    in two states that agree on `box`'s messages, its key, its open challenges and the limits. -/
theorem read_isolated {now : Nat} {st st' : State} {box body : String}
    (hm : st.mailbox box = st'.mailbox box) (hk : st.keys.get? box = st'.keys.get? box)
    (hc : ∀ n, st.challengeFor box n = st'.challengeFor box n) (hl : st.limits = st'.limits) :
    readMailbox now st box body = readMailbox now st' box body := by
  have hf : ∀ a l, fetch st box a l = fetch st' box a l := fun a l => by simp [fetch, hm]
  have hr : ∀ a l, fetchResponse st box a l = fetchResponse st' box a l := fun a l => by
    simp only [fetchResponse, hf, hl]
  have ha : ∀ act x, authorize now st box act x = authorize now st' box act x := fun act x => by
    simp only [authorize, hk, hc]
  simp only [readMailbox, ha, hr, hl]

/-- The state after a request is the replay of the log with the request's event: if the state is
    the replay of `log`, it stays the replay of the log the server writes. -/
theorem route_log (now : Nat) (init st : State) (log : List Event) (h : st = init.applyAll log)
    (req : Request) :
    (route now st req).1 = init.applyAll (log ++ (handle now st req).1.toList) := by
  simp only [route, State.applyAll, h, List.foldl_append]

end LeanChat.Server
