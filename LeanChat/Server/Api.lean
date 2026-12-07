import Lean.Data.Json
import Std.Data.HashMap
import LeanChat.OpenPGP.KeyFile
import LeanChat.OpenPGP.KeyCheck
import LeanChat.OpenPGP.Message
import LeanChat.Protocol.Concrete
import LeanChat.Protocol.Rotation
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
| `POST` | `/v1/mailbox/{fpr}`                    | `{message}`           | `201 {id}`                               |
| `GET`  | `/v1/mailbox/{fpr}?after=ID&limit=N`   |                       | `200 {messages: [{id, message}], next}`  |

Errors are `{error}` with status 400 (malformed), 404 (unknown), 405 (wrong method), 409 (name
or key already registered) or 413 (too large); `Server.Http` adds 500 when the log cannot be written.
`fpr` is a lean-chat fingerprint in hex; keys and messages are armored. Message ids are increasing
across all mailboxes; `next` is the id to pass as `after` to continue.

**Limits** (Stage 19). A key is registered under one name, and a name holds one key. Messages are
accepted only for registered keys, so mailboxes are as many as users. A mailbox keeps its newest
`maxMailbox` messages: when it is full, the oldest is dropped. A reader that far behind loses
messages, which the threat model allows (the server can always drop them); refusing new messages
instead would close a full mailbox for good, since there is no way to delete messages.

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
  /-- Messages kept per mailbox (the newest); at least 1. -/
  maxMailbox : Nat := 10000

/-- A change to the state; what the server's log records. -/
inductive Event where
  | registered (u : User)
  | stored (box : String) (m : Stored)
  /-- The name's key named its successor in `notice` (a rotation notice file); `u` holds the new key. -/
  | rotated (name : String) (notice : String) (u : User)
  /-- The key with fingerprint `fpr` (lower-case hex) was revoked by `revocation` (armored). -/
  | revoked (fpr : String) (revocation : String)
  deriving Repr, Inhabited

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
  nextId : Nat := 1
  limits : Limits := {}

/-- The last `n` elements of `a`. -/
def keepLast {α : Type} (n : Nat) (a : Array α) : Array α :=
  if a.size ≤ n then a else (a.toList.drop (a.size - n)).toArray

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
    { st with mailboxes := st.mailboxes.insert box (keepLast st.limits.maxMailbox ((st.mailboxes.getD box #[]).push m)),
              nextId := max st.nextId (m.id + 1) }

def State.applyAll (st : State) (es : List Event) : State := es.foldl State.apply st

/-- A request, reduced to what the API looks at. -/
structure Request where
  method : String
  /-- The request target: path and query, e.g. `/v1/mailbox/ab…?after=3`. -/
  target : String
  body : String := ""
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
  (st.apply (.stored box ⟨st.nextId, message⟩), st.nextId)

def post (st : State) (box : String) (body : String) : Option Event × Response :=
  if !st.owners.contains box then (none, failure 404 "no registered user has the key with this fingerprint")
  else match (do
      let j ← (json? body).mapError (400, ·)
      let text ← (j.getObjValAs? String "message").mapError (400, ·)
      checkMessage st.limits text : Except (Nat × String) String) with
  | .error (status, e) => (none, failure status e)
  | .ok message =>
    (some (.stored box ⟨st.nextId, message⟩), created (Lean.Json.mkObj [("id", st.nextId)]))

/-- The messages of a mailbox after `after`, at most `limit`. -/
def fetch (st : State) (box : String) (after limit : Nat) : List Stored :=
  ((st.mailboxes.getD box #[]).toList.filter (·.id > after)).take limit

def fetchResponse (st : State) (box : String) (params : List (String × String)) : Response :=
  let num (k : String) (default : Nat) : Option Nat :=
    match params.lookup k with
    | some v => v.toNat?
    | none => some default
  match num "after" 0, num "limit" st.limits.defaultPage with
  | some after, some limit =>
    if limit = 0 ∨ limit > st.limits.maxPage then
      failure 400 s!"limit must be between 1 and {st.limits.maxPage}"
    else
      let msgs := fetch st box after limit
      let next := (msgs.getLast?.map (·.id)).getD after
      ok (Lean.Json.mkObj [
        ("messages", Lean.Json.arr (msgs.map fun m => Lean.Json.mkObj [("id", m.id), ("message", m.message)]).toArray),
        ("next", next)])
  | _, _ => failure 400 "after and limit must be numbers"

/-- The whole API: the response to a request, and the change it makes. `now` is the current time
    (for checking keys). -/
def handle (now : Nat) (st : State) (req : Request) : Option Event × Response :=
  match splitTarget req.target with
  | none => (none, failure 400 "malformed request target")
  | some (segs, params) =>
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
    | "GET", ["v1", "mailbox", f] =>
      match mailboxKey f with
      | some box => (none, fetchResponse st box params)
      | none => (none, failure 400 "a mailbox is named by a lean-chat fingerprint (64 hex digits)")
    | _, ["v1", "health"] | _, ["v1", "users"] | _, ["v1", "users", _] | _, ["v1", "mailbox", _]
    | _, ["v1", "users", _, "rotation"] | _, ["v1", "users", _, "revocation"] =>
      (none, failure 405 s!"method {req.method} is not allowed here")
    | _, _ => (none, failure 404 "no such endpoint")

/-- `handle`, with its change applied. -/
def route (now : Nat) (st : State) (req : Request) : State × Response :=
  let (e, r) := handle now st req
  (st.applyAll e.toList, r)

/-! ## Proofs -/

/-- Pushing onto a mailbox and keeping the last `n` (`n ≥ 1`) keeps the new element, and at most one
    more element than before. -/
theorem keepLast_push {α : Type} (n : Nat) (hn : 0 < n) (a : Array α) (x : α) :
    x ∈ (keepLast n (a.push x)).toList ∧ (keepLast n (a.push x)).toList.length ≤ a.size + 1 := by
  unfold keepLast
  split
  · simp
  · rename_i h
    simp only [Array.size_push] at h
    simp only [Array.toList_push, Array.size_push]
    rw [List.drop_append_of_le_length (by simp only [Array.length_toList]; omega)]
    simp only [List.mem_append, List.mem_singleton, or_true, List.length_append,
      List.length_drop, Array.length_toList, List.length_singleton]
    exact ⟨trivial, by omega⟩

/-- A message stored in a mailbox is in the next fetch from it, from any earlier id. -/
theorem fetch_store (st : State) (box message : String) (after : Nat) (hafter : after < st.nextId)
    (limit : Nat) (hlimit : (st.mailboxes.getD box #[]).size < limit) (hcap : 0 < st.limits.maxMailbox) :
    ⟨st.nextId, message⟩ ∈ fetch (store st box message).1 box after limit := by
  obtain ⟨hmem, hlen⟩ := keepLast_push st.limits.maxMailbox hcap (st.mailboxes.getD box #[])
    (⟨st.nextId, message⟩ : Stored)
  simp only [fetch, store, State.apply, Std.HashMap.getD_insert_self]
  rw [List.take_of_length_le (Nat.le_trans (List.length_filter_le _ _) (by omega))]
  simp only [List.mem_filter, gt_iff_lt, decide_eq_true_eq]
  exact ⟨hmem, hafter⟩

/-- The state after a request is the replay of the log with the request's event: if the state is
    the replay of `log`, it stays the replay of the log the server writes. -/
theorem route_log (now : Nat) (init st : State) (log : List Event) (h : st = init.applyAll log)
    (req : Request) :
    (route now st req).1 = init.applyAll (log ++ (handle now st req).1.toList) := by
  simp only [route, State.applyAll, h, List.foldl_append]

end LeanChat.Server
