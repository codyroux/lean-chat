import Lean.Data.Json
import Std.Data.HashMap
import LeanChat.OpenPGP.KeyFile
import LeanChat.OpenPGP.KeyCheck
import LeanChat.OpenPGP.Message
import LeanChat.Protocol.Concrete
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
| `GET`  | `/v1/users/{name}`                     |                       | `200 {name, fingerprint, publicKey}`     |
| `POST` | `/v1/mailbox/{fpr}`                    | `{message}`           | `201 {id}`                               |
| `GET`  | `/v1/mailbox/{fpr}?after=ID&limit=N`   |                       | `200 {messages: [{id, message}], next}`  |

Errors are `{error}` with status 400 (malformed), 404 (unknown), 405 (wrong method), 409 (name
taken) or 413 (too large). `fpr` is a lean-chat fingerprint in hex; keys and messages are armored.
Message ids are increasing across all mailboxes; `next` is the id to pass as `after` to continue.

`route` is the whole API; `Server.Http` runs it behind `Std.Http.Server`. Proved: `fetch_store`, a
message stored in a mailbox is in the next fetch from it, from any earlier id, if the page is large
enough.
-/

namespace LeanChat.Server

open LeanChat.OpenPGP LeanChat.Protocol.Concrete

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

structure State where
  users : Std.HashMap String User := {}
  /-- Mailboxes by recipient fingerprint (lower-case hex), oldest first. -/
  mailboxes : Std.HashMap String (Array Stored) := {}
  nextId : Nat := 1
  limits : Limits := {}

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

def register (now : Nat) (st : State) (body : String) : State × Response :=
  match (do
      let j ← json? body
      let name ← j.getObjValAs? String "name"
      let key ← j.getObjValAs? String "publicKey"
      pure (name, key) : Except String (String × String)) with
  | .error e => (st, failure 400 e)
  | .ok (name, keyText) =>
    if !profileNameOk name then (st, failure 400 "invalid name (letters, digits, '.', '_', '-'; at most 64)")
    else if st.users.contains name then (st, failure 409 s!"the name '{name}' is taken")
    else match readKeyBlock (Bytes.ofString keyText) with
      | .error e => (st, failure 400 s!"not a public key: {e}")
      | .ok b =>
        match checkKey b now with
        | .error e => (st, failure 400 s!"the key cannot be used: {e}")
        | .ok _ =>
          let u : User := { name, fingerprint := fingerprint b, publicKey := armorKey b }
          ({ st with users := st.users.insert name u },
           created (Lean.Json.mkObj [("name", name), ("fingerprint", hexOf u.fingerprint)]))

def lookup (st : State) (name : String) : Response :=
  match st.users.get? name with
  | some u => ok (Lean.Json.mkObj [("name", u.name), ("fingerprint", hexOf u.fingerprint), ("publicKey", u.publicKey)])
  | none => failure 404 s!"no user named '{name}'"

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
  let id := st.nextId
  ({ st with mailboxes := st.mailboxes.insert box ((st.mailboxes.getD box #[]).push ⟨id, message⟩),
             nextId := id + 1 }, id)

def post (st : State) (box : String) (body : String) : State × Response :=
  match (do
      let j ← (json? body).mapError (400, ·)
      let text ← (j.getObjValAs? String "message").mapError (400, ·)
      checkMessage st.limits text : Except (Nat × String) String) with
  | .error (status, e) => (st, failure status e)
  | .ok message =>
    let (st', id) := store st box message
    (st', created (Lean.Json.mkObj [("id", id)]))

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

/-- The whole API. `now` is the current time (for checking keys). -/
def route (now : Nat) (st : State) (req : Request) : State × Response :=
  match splitTarget req.target with
  | none => (st, failure 400 "malformed request target")
  | some (segs, params) =>
    match req.method, segs with
    | "GET", ["v1", "health"] => (st, ok (Lean.Json.mkObj [("status", "ok"), ("version", LeanChat.version)]))
    | "POST", ["v1", "users"] => register now st req.body
    | "GET", ["v1", "users", name] => (st, lookup st name)
    | "POST", ["v1", "mailbox", f] =>
      match mailboxKey f with
      | some box => post st box req.body
      | none => (st, failure 400 "a mailbox is named by a lean-chat fingerprint (64 hex digits)")
    | "GET", ["v1", "mailbox", f] =>
      match mailboxKey f with
      | some box => (st, fetchResponse st box params)
      | none => (st, failure 400 "a mailbox is named by a lean-chat fingerprint (64 hex digits)")
    | _, ["v1", "health"] | _, ["v1", "users"] | _, ["v1", "users", _] | _, ["v1", "mailbox", _] =>
      (st, failure 405 s!"method {req.method} is not allowed here")
    | _, _ => (st, failure 404 "no such endpoint")

/-! ## Proofs -/

/-- A message stored in a mailbox is in the next fetch from it, from any earlier id. -/
theorem fetch_store (st : State) (box message : String) (after : Nat) (hafter : after < st.nextId)
    (limit : Nat)
    (hlimit : (st.mailboxes.getD box #[]).size < limit) :
    ⟨st.nextId, message⟩ ∈ fetch (store st box message).1 box after limit := by
  have hl := List.length_filter_le (fun x : Stored => decide (after < x.id)) (st.mailboxes.getD box #[]).toList
  simp only [Array.length_toList] at hl
  simp only [fetch, store, Std.HashMap.getD_insert_self, Array.toList_push, List.filter_append,
    List.filter_cons, List.filter_nil, gt_iff_lt, hafter, decide_true, ite_true]
  rw [List.take_of_length_le (by simp only [List.length_append, List.length_singleton]; omega)]
  simp

end LeanChat.Server
