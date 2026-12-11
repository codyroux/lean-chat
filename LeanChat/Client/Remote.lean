import LeanChat.Net.HttpClient
import LeanChat.Client.Display
import LeanChat.Protocol.Access
import LeanChat.OpenPGP.KeyGen

/-!
# The server's API, from the client (`docs/PLAN.md` §2.1)

Typed calls to the endpoints of `Server.Api`, over `Net.HttpClient`. A refusal by the server (any status
other than the one the call expects) is an `IO` error carrying the server's own `error` text and the
status; `lookup` returns `none` for an unknown name.

The server is untrusted: these functions only check that answers are well-formed. What they return
(keys, fingerprints, messages) is checked by the client: keys against pinned fingerprints, messages
by `Protocol.Core.receive`.

**Mailbox access** (Stage 49, D30): reading a mailbox and deleting from it are signed by the
mailbox's key (`me`) over a challenge from the server (`access`): `fetch` and `deleteUpto` each ask
for a challenge first. Posting is anonymous. Since Stage 55 (D39, red-team round 2 S3), the
statement names the URL the client connects to (`accessFor`, `accessFor_audience`), so a server
cannot use it at another; and plain `http://` is allowed only to loopback (D41, `Server.parse`).
-/

namespace LeanChat.Client.Remote

open LeanChat.Net

/-- A server: its base URL and the HTTP client's settings. -/
structure Server where
  url : Url
  http : Net.Config := {}

/-- A server's URL: plain `http://` only to loopback (Stage 55, D41, `Url.parseServer`; and
    `Net.request` refuses any other). -/
def Server.parse (url : String) : Except String Server := do
  return { url := ← Url.parseServer url }

/-- A user as the server reports it. -/
structure User where
  name : String
  /-- Lower-case hex, as sent by the server (not yet checked against anything). -/
  fingerprint : String
  publicKey : String
  /-- The name's rotation notice files, oldest first (Stage 42). -/
  rotations : List String := []
  /-- Revocations of keys the name holds or held, armored. -/
  revocations : List String := []
  deriving Repr

structure Message where
  id : Nat
  message : String
  deriving Repr, DecidableEq

/-- A page of a mailbox; `next` is the id to pass as `after` for the next page. -/
structure Page where
  messages : List Message
  next : Nat
  deriving Repr

/-- The server's refusal, as an error message. The server's text is quoted (`Display.quote`): it
    stays on one line and cannot pass for the client's own words (Stage 46, red-team F1). -/
def refusal (status : Nat) (j : Lean.Json) : IO.Error :=
  match j.getObjValAs? String "error" with
  | .ok e => IO.userError s!"the server refused (HTTP {status}); it said {quote e}"
  | .error _ => IO.userError s!"the server refused (HTTP {status})"

def field {α : Type} [Lean.FromJson α] (j : Lean.Json) (name : String) : IO α :=
  match j.getObjValAs? α name with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"unexpected answer from the server: {e}")

/-- Call `path` and require the status `expect`. -/
def call (srv : Server) (method path : String) (expect : Nat) (body : Option Lean.Json := none) :
    IO Lean.Json := do
  let (status, j) ← requestJson srv.http method (srv.url.resolve path) body
  if status ≠ expect then throw (refusal status j)
  return j

/-- A user name or fingerprint as a path segment: the characters the API allows, nothing else. -/
def segment (s : String) : IO String := do
  unless !s.isEmpty && s.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '-') do
    throw (IO.userError s!"not a valid name: {s}")
  return s

/-- `GET /v1/health`: the server's version. -/
def health (srv : Server) : IO String := do
  let j ← call srv "GET" "/v1/health" 200
  field j "version"

/-- `POST /v1/users`: register `name` with an armored public key; the fingerprint the server computed. -/
def register (srv : Server) (name publicKey : String) : IO String := do
  let j ← call srv "POST" "/v1/users" 201 (some (Lean.Json.mkObj [("name", name), ("publicKey", publicKey)]))
  field j "fingerprint"

/-- `GET /v1/users/{name}`; `none` if the server knows no such user. -/
def lookup (srv : Server) (name : String) : IO (Option User) := do
  let (status, j) ← requestJson srv.http "GET" (srv.url.resolve s!"/v1/users/{← segment name}")
  if status == 404 then return none
  if status ≠ 200 then throw (refusal status j)
  let list (k : String) : List String :=
    match j.getObjValAs? (Array String) k with
    | .ok a => a.toList
    | .error _ => []
  return some { name := ← field j "name", fingerprint := ← field j "fingerprint", publicKey := ← field j "publicKey",
                rotations := list "rotations", revocations := list "revocations" }

/-- `POST /v1/users/{name}/rotation`: publish a rotation notice file; the new key's fingerprint. -/
def postRotation (srv : Server) (name notice : String) : IO String := do
  let j ← call srv "POST" s!"/v1/users/{← segment name}/rotation" 201 (some (Lean.Json.mkObj [("notice", notice)]))
  field j "fingerprint"

/-- `POST /v1/users/{name}/revocation`: publish a revocation certificate; the revoked key's
    fingerprint. -/
def postRevocation (srv : Server) (name revocation : String) : IO String := do
  let j ← call srv "POST" s!"/v1/users/{← segment name}/revocation" 201
    (some (Lean.Json.mkObj [("revocation", revocation)]))
  field j "fingerprint"

/-- `POST /v1/mailbox/{fpr}`: deliver an armored message; its id on the server. -/
def post (srv : Server) (fpr : String) (message : String) : IO Nat := do
  let j ← call srv "POST" s!"/v1/mailbox/{← segment fpr}" 201 (some (Lean.Json.mkObj [("message", message)]))
  field j "id"

/-- What posting a message gave: its id, or the server's refusal (status and reason). -/
inductive PostResult where
  | posted (id : Nat)
  | refused (status : Nat) (reason : String)
  deriving Repr, DecidableEq

/-- `POST /v1/mailbox/{fpr}`, telling a refusal by the server apart from a failure to reach it (thrown). -/
def tryPost (srv : Server) (fpr : String) (message : String) : IO PostResult := do
  let (status, j) ← requestJson srv.http "POST" (srv.url.resolve s!"/v1/mailbox/{← segment fpr}")
    (some (Lean.Json.mkObj [("message", message)]))
  if status == 201 then return .posted (← field j "id")
  return .refused status (toString (refusal status j))

/-- `POST /v1/mailbox/{fpr}/challenge`: a fresh nonce for one access to the mailbox. -/
def challenge (srv : Server) (fpr : String) : IO (List UInt8) := do
  let j ← call srv "POST" s!"/v1/mailbox/{← segment fpr}/challenge" 201
  let n : String ← field j "nonce"
  match Hex.decode n with
  | some b => if b.size = 16 then pure b.toList else throw (IO.userError "unexpected answer from the server: a challenge is 16 bytes")
  | none => throw (IO.userError "unexpected answer from the server: the challenge is not hex")

/-- **The access statement the client signs** (Stage 55, D39): for `me`'s mailbox, `action`, the
    challenge `nonce`, and the server the client connects to, `url` (its canonical form). -/
def accessFor (url : Url) (me : OpenPGP.SecretKeyBlock) (nonce : List UInt8) (action : Protocol.AccessAction) :
    Protocol.Access :=
  { nonce, mailbox := Protocol.Concrete.fingerprint me.pub, action,
    audience := Protocol.audienceOf url.canonical }

/-- The statement names the server the client connects to: a signature over it is refused by every
    server that does not list `url` among its own (`Server.authorize_other_server`). -/
theorem accessFor_audience (url : Url) (me : OpenPGP.SecretKeyBlock) (nonce : List UInt8)
    (action : Protocol.AccessAction) :
    (accessFor url me nonce action).audience = Protocol.audienceOf url.canonical ∧
      (accessFor url me nonce action).mailbox = Protocol.Concrete.fingerprint me.pub ∧
      (accessFor url me nonce action).action = action :=
  ⟨rfl, rfl, rfl⟩

/-- An access signature by `me` (the mailbox's key) for `action` on its mailbox, over a fresh
    challenge, naming this server (`accessFor`): hex, for the request body. -/
def access (srv : Server) (me : OpenPGP.SecretKeyBlock) (action : Protocol.AccessAction) : IO String := do
  let nonce ← challenge srv (Protocol.Concrete.hexOf (Protocol.Concrete.fingerprint me.pub))
  match Protocol.accessBy me (← OpenPGP.KeyGen.now) (accessFor srv.url me nonce action) with
  | .ok sm => pure (Protocol.Concrete.hexOf sm.serialize)
  | .error e => throw (IO.userError s!"cannot sign the mailbox access: {e}")

/-- `POST /v1/mailbox/{fpr}/read`, signed by `me`, the mailbox's key: the messages after id `after`,
    oldest first. -/
def fetch (srv : Server) (me : OpenPGP.SecretKeyBlock) (after : Nat := 0) (limit : Nat := 50) : IO Page := do
  let fpr := Protocol.Concrete.hexOf (Protocol.Concrete.fingerprint me.pub)
  let acc ← access srv me .read
  let j ← call srv "POST" s!"/v1/mailbox/{← segment fpr}/read" 200
    (some (Lean.Json.mkObj [("access", acc), ("after", after), ("limit", limit)]))
  let items : Array Lean.Json ← field j "messages"
  let messages ← items.toList.mapM fun m => do
    pure ({ id := ← field m "id", message := ← field m "message" } : Message)
  return { messages, next := ← field j "next" }

/-- `POST /v1/mailbox/{fpr}/delete`, signed by `me`: delete the messages with id at most `upto`,
    which the client has saved. How many the server deleted. -/
def deleteUpto (srv : Server) (me : OpenPGP.SecretKeyBlock) (upto : Nat) : IO Nat := do
  let fpr := Protocol.Concrete.hexOf (Protocol.Concrete.fingerprint me.pub)
  let acc ← access srv me (.delete upto)
  let j ← call srv "POST" s!"/v1/mailbox/{← segment fpr}/delete" 200
    (some (Lean.Json.mkObj [("access", acc), ("upto", upto)]))
  field j "deleted"

end LeanChat.Client.Remote
