import LeanChat.Client.Commands
import LeanChat.Client.Remote

/-!
# The online client commands (Stage 18)

```
lean-chat register NAME [--server URL]        publish this profile's key under NAME
lean-chat contact fetch NAME [--fingerprint FPR] [--server URL]
lean-chat send NAME [TEXT...] [--server URL]  a message to a contact, through the server
lean-chat inbox [--server URL]                fetch, check and show new messages
lean-chat revoke [--reason R] [--text T] [-o FILE]   revoke this profile's key, and publish it
lean-chat rotate [USERID] [-o FILE]           a new key for this profile, named by the old one
lean-chat rotate --republish                  publish what the server has not acknowledged
```

`register` remembers the server in the profile (`server.json`); the other commands use it unless
`--server` is given.

**HTTPS** (Stage 21). An `https://` server needs `--server-pin` (the SHA-256 pin of its key, which
its operator gives out; `lean-chat-server` prints it at startup) or `--server-ca FILE` (CA
certificates). `register` saves them with the server, so the other commands use them too. TLS is
defence in depth: it hides metadata from onlookers, but nothing below depends on it.

The server is untrusted (D3), so nothing it says is believed without a check:
* **Keys** (`contact fetch`): the key the server sends for a name is pinned only once its lean-chat
  fingerprint matches the one the user got from the contact out of band: given with `--fingerprint`,
  or confirmed at a terminal by typing its last group after seeing it (D25). Otherwise nothing is pinned. This is the
  key-binding step of `Environment.keyBinding`.
* **Messages** (`inbox`): each goes through `Client.receiveOne` (checks 1–6 of
  `Protocol.Core.receive`; early messages held and released in order), exactly as `open` does. A
  message is shown only after the inbox is saved; a rejected message is reported (with the reason)
  and not shown; what is still held is summarized at the end.
* **The cursor**: `server.json` records, per server and mailbox, the last message id read, so `inbox`
  asks only for newer messages. It is saved after the messages of a page are processed, so a crash
  makes the next `inbox` fetch them again, and check 6 rejects them as replays. A server that
  skips messages can only drop them, which it can always do.

`inbox` holds the profile lock from the first fetch to the last save, so two `inbox` processes on
one profile never interleave: the second is refused.

**Rotation and revocation** (Stage 42, `docs/PLAN.md` §10.4):
* `revoke` revokes the profile's key (reason `compromised` unless `--reason` says otherwise): the
  revocation is stored with the key, so nothing more is sent with it, published to the server the
  profile registered with, and written to `-o FILE` or shown, for contacts without the server
  (`contact import`). Run again, it publishes the same revocation again. `--certificate FILE`
  publishes a certificate made ahead (`revocation.asc`), for a key that is lost.
* `rotate` makes a new key, has the old key sign a rotation notice naming it, keeps the old secret key
  under `former/` (to read messages still in flight to it), starts the sent counters again (the new
  key is a new sender), and publishes the notice; it is also written to `-o FILE` or shown. It needs
  an empty outbox, so that nothing composed with the old key is posted after contacts have moved.
  Stage 51 (D31): the notice is kept (`rotation-pending.json`) until the server has it, and `rotate`
  refuses while it is; `rotate --republish` (`republish`) brings the server from the key it holds to
  the profile's, one notice at a time (`noticeChain`: the kept notices, or the former keys signing
  them again, each naming the successor recorded with it). `inbox` deletes former keys 30 days after
  their rotation (`Profile.expireFormer`), unless kept (`--keep-former`) or a notice is pending.
* **Updates**: `send` looks up its contact on the server first, `inbox` all contacts fetched from the
  server, and `contact fetch` a contact it already has; rotation notices and revocations found there
  are applied (`Client.Contacts`), and reported. `inbox` also reads the mailboxes of the profile's
  former keys (`receiveAllKeys`); each key's messages are their own streams, numbered, held and
  skipped apart (D26, Stage 47).

Proved: `ServerConfig.cursor_setCursor`, the cursor saved is the one read back;
`pageCursor_received` (Stage 55, D40), the cursor after a page is the old one or the id of a
message the page held, never a number the server chose, so the client asks to delete only what it
was handed.
-/

namespace LeanChat.Client

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-! ## The profile's server settings (`server.json`) -/

/-- How far a mailbox on a server has been read. -/
structure Cursor where
  server : String
  mailbox : String
  after : Nat
  deriving Repr, DecidableEq

structure ServerConfig where
  /-- The server `register` used. -/
  server : Option String := none
  /-- The name registered there. -/
  name : Option String := none
  /-- The pin(s) of the server's TLS key (`https://` only). -/
  pin : Option String := none
  /-- A file of CA certificates for the server (`https://` only), as an absolute path. -/
  ca : Option String := none
  cursors : List Cursor := []
  deriving Repr, DecidableEq

def ServerConfig.toJson (c : ServerConfig) : Lean.Json :=
  Lean.Json.mkObj [("version", 1), ("server", Lean.toJson c.server), ("name", Lean.toJson c.name),
    ("pin", Lean.toJson c.pin), ("ca", Lean.toJson c.ca),
    ("cursors", Lean.Json.arr (c.cursors.map fun k =>
      Lean.Json.mkObj [("server", k.server), ("mailbox", k.mailbox), ("after", k.after)]).toArray)]

def ServerConfig.fromJson? (j : Lean.Json) : Except String ServerConfig := do
  let v ← j.getObjValAs? Nat "version"
  unless v == 1 do throw s!"unknown version {v}"
  let server ← j.getObjValAs? (Option String) "server"
  let name ← j.getObjValAs? (Option String) "name"
  -- Added in Stage 21; absent from older files.
  let opt (k : String) : Except String (Option String) :=
    match j.getObjVal? k with
    | .ok v => Lean.fromJson? v
    | .error _ => pure none
  let pin ← opt "pin"
  let ca ← opt "ca"
  let items ← j.getObjValAs? (Array Lean.Json) "cursors"
  let cursors ← items.toList.mapM fun k => do
    return ({ server := ← k.getObjValAs? String "server", mailbox := ← k.getObjValAs? String "mailbox",
              after := ← k.getObjValAs? Nat "after" } : Cursor)
  return { server, name, pin, ca, cursors }

def ServerConfig.parse (text : String) : Except String ServerConfig := do
  ServerConfig.fromJson? (← Lean.Json.parse text)

/-- The last id read from `mailbox` on `server` (0: nothing read yet). -/
def ServerConfig.cursor (c : ServerConfig) (server mailbox : String) : Nat :=
  ((c.cursors.find? fun k => k.server == server && k.mailbox == mailbox).map (·.after)).getD 0

def ServerConfig.setCursor (c : ServerConfig) (server mailbox : String) (after : Nat) : ServerConfig :=
  { c with cursors := c.cursors.filter (fun k => !(k.server == server && k.mailbox == mailbox)) ++
      [{ server, mailbox, after }] }

/-- The cursor just set is the one read back. -/
theorem ServerConfig.cursor_setCursor (c : ServerConfig) (server mailbox : String) (after : Nat) :
    (c.setCursor server mailbox after).cursor server mailbox = after := by
  have h : (c.cursors.filter (fun k => !(k.server == server && k.mailbox == mailbox))).find?
      (fun k => k.server == server && k.mailbox == mailbox) = none := by
    rw [List.find?_eq_none]
    intro k hk
    simp only [List.mem_filter] at hk
    have := hk.2
    revert this
    cases (k.server == server && k.mailbox == mailbox) <;> simp
  unfold ServerConfig.cursor ServerConfig.setCursor
  rw [List.find?_append, h]
  simp

def Profile.loadServerConfig (p : Profile) : IO ServerConfig := do
  match ← readTextIfExists p.serverPath with
  | some text => orThrowAt p.serverPath (ServerConfig.parse text)
  | none => return {}

def Profile.saveServerConfig (p : Profile) (c : ServerConfig) : IO Unit := do
  p.ensureDir
  writeAtomic p.serverPath (c.toJson.pretty ++ "\n")

/-! ## Receiving -/

/-- The bytes of an armored message from the server. -/
def decodeWire (text : String) : Except String (List UInt8) := do
  let blk ← (Armor.decode text).mapError (s!"not an armored message: {·}")
  unless blk.kind == Armor.Kind.message do throw "not an armored OpenPGP message"
  return Bytes.toList blk.data

/-- What happened to a message fetched from the server. -/
inductive Fetched where
  | delivered (id : Nat) (d : Delivered)
  /-- Early, so held (D10): from `sender`, message `got` (counting from 0) before message `expected`. -/
  | held (id : Nat) (sender : String) (expected got : Nat)
  | rejected (id : Nat) (reason : String)
  /-- A held message, message `seq` (counting from 0) from `sender`, retried in its turn and
      rejected (D27): not shown, and reported. -/
  | heldRejected (sender : String) (seq : Nat) (reason : String)

structure InboxResult where
  delivered : Nat := 0
  held : Nat := 0
  rejected : Nat := 0
  /-- After the last page: for each sender with held messages, what is missing (`heldReport`). -/
  waiting : List String := []
  deriving Repr, DecidableEq

/-- Report what happened to the held messages retried after a message (D27): those delivered, and
    those rejected, with the reason. The counts. -/
def reportReleased (me : SecretKeyBlock) (contacts : List Contact) (id : Nat) (report : Fetched → IO Unit)
    (released : List Released) : IO (Nat × Nat) := do
  let mut n := (0, 0)
  for x in released do
    match x with
    | .delivered _ d =>
      n := (n.1 + 1, n.2)
      report (.delivered id d)
    | .rejected h r =>
      n := (n.1, n.2 + 1)
      report (.heldRejected (senderName contacts h.fromFpr) h.seq (explainRejection me contacts h.wire r))
  return n

/-- **The cursor after a page** (Stage 55, D40, red-team round 2 S3): the largest id among the
    messages the page held, or the old cursor `after` if none is larger. The server's own `next` is
    not used: the server chose it, and a larger one would make the client skip messages, and sign
    their deletion unread. -/
def pageCursor (after : Nat) (ids : List Nat) : Nat := ids.foldl max after

theorem foldl_max_mem (a : Nat) (ids : List Nat) : ids.foldl max a = a ∨ ids.foldl max a ∈ ids := by
  induction ids generalizing a with
  | nil => simp
  | cons j js ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (max a j) with h | h
    · rw [h]
      rcases Nat.le_total a j with hj | hj
      · exact .inr (.inl (Nat.max_eq_right hj))
      · exact .inl (Nat.max_eq_left hj)
    · exact .inr (.inr h)

theorem foldl_max_ge (a : Nat) (ids : List Nat) : a ≤ ids.foldl max a ∧ ∀ i ∈ ids, i ≤ ids.foldl max a := by
  induction ids generalizing a with
  | nil => simp
  | cons j js ih =>
    obtain ⟨h1, h2⟩ := ih (max a j)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨Nat.le_trans (Nat.le_max_left a j) h1, ?_⟩
    rintro i (rfl | hi)
    · exact Nat.le_trans (Nat.le_max_right a i) h1
    · exact h2 i hi

/-- **The cursor never passes what was received** (D40): it is the old cursor or the id of a
    message in the page; it does not go back; and every message of the page is at or below it. So
    the client deletes (up to its cursor) only what it was handed and has handled, or what was
    already behind its cursor: from an honest server, whose page holds every stored message after
    the cursor up to its last, that is every message up to the cursor. -/
theorem pageCursor_received (after : Nat) (ids : List Nat) :
    (pageCursor after ids = after ∨ pageCursor after ids ∈ ids) ∧ after ≤ pageCursor after ids ∧
      ∀ i ∈ ids, i ≤ pageCursor after ids :=
  ⟨foldl_max_mem after ids, (foldl_max_ge after ids).1, (foldl_max_ge after ids).2⟩

/-- Fetch the mailbox of the profile's key `key` (default: its current key) from its cursor, page by
    page (at most `pageSize` messages each, each read signed by that key, Stage 49), and receive each
    message with that key
    (`Client.receiveOne`: checks 1–6, early messages held, held messages released in order, each in
    its stream, D26). What a message changes is saved (inbox, then held messages) before `report` is
    called; the cursor is saved after each page, and then the server is asked to delete the messages
    up to it. The cursor is the largest id the page held (`pageCursor`, Stage 55, D40), never a
    number the server chose. At the end, `waiting` says what is still held. The
    caller holds the profile lock (`receiveNew`, or `chat` for its whole session). -/
def receiveHeld (p : Profile) (srv : Remote.Server) (report : Fetched → IO Unit) (pageSize : Nat := 50)
    (key : Option SecretKeyBlock := none) : IO InboxResult := do
    let me ← match key with
      | some k => pure k
      | none => p.loadSecret
    let contacts ← p.loadContacts
    let mut st ← p.loadState
    let mailbox := hexOf (fingerprint me.pub)
    let url := toString srv.url
    let mut after := (← p.loadServerConfig).cursor url mailbox
    let mut res : InboxResult := {}
    repeat
      let page ← Remote.fetch srv me after pageSize
      let next := pageCursor after (page.messages.map (·.id))
      for m in page.messages do
        match decodeWire m.message with
        | .error e =>
          res := { res with rejected := res.rejected + 1 }
          report (.rejected m.id e)
        | .ok w =>
          let (st', dec, released) := receiveOne me contacts (← KeyGen.now) st w
          st ← if st' != st then p.saveReceived st' else pure st'
          match dec with
          | .delivered d =>
            res := { res with delivered := res.delivered + 1 }
            report (.delivered m.id d)
          | .held sender expected got =>
            res := { res with held := res.held + 1 }
            report (.held m.id sender expected got)
          | .rejected r =>
            res := { res with rejected := res.rejected + 1 }
            report (.rejected m.id (explainRejection me contacts w r))
          let (nd, nr) ← reportReleased me contacts m.id report released
          res := { res with delivered := res.delivered + nd, rejected := res.rejected + nr }
      -- No progress: an empty page. The cursor is the largest id received (`pageCursor`), never the
      -- server's `next` (Stage 55, D40).
      if next ≤ after then break
      after := next
      p.saveServerConfig ((← p.loadServerConfig).setCursor url mailbox after)
      -- Everything up to the cursor is saved (inbox, held messages) or was rejected: the server may
      -- delete it (Stage 49), which keeps the mailbox from filling. If that fails, the next
      -- `inbox` deletes it.
      try discard (Remote.deleteUpto srv me after) catch _ => pure ()
      if page.messages.length < pageSize then break
    return { res with waiting := heldReport contacts (fingerprint me.pub) st }

/-- `receiveHeld`, holding the profile lock. -/
def receiveNew (p : Profile) (srv : Remote.Server) (report : Fetched → IO Unit) (pageSize : Nat := 50) :
    IO InboxResult :=
  p.withLock (receiveHeld p srv report pageSize)

/-! ## Sending, through the outbox (D11) -/

/-- What happened to a message posted from the outbox. -/
inductive Posted where
  | sent (o : Outgoing) (id : Nat)
  /-- The server refused it (HTTP 4xx): retrying cannot help, so it left the outbox. The recipient
      will find it missing, and can skip it. -/
  | dropped (o : Outgoing) (reason : String)
  /-- The recipient's mailbox is full (HTTP 507, Stage 49): it stays in the outbox, to be posted
      once the recipient has read their mailbox. -/
  | kept (o : Outgoing) (reason : String)

/-- Post one outbox message, and take it out of the outbox if the server took it or refused it. A
    failure to reach the server, or a server error (5xx), is thrown and leaves it in the outbox. The
    caller holds the lock. -/
def postQueued (p : Profile) (srv : Remote.Server) (o : Outgoing) : IO Posted := do
  match ← Remote.tryPost srv (hexOf o.to) o.message with
  | .posted id =>
    p.unqueueLocked o
    return .sent o id
  | .refused status reason =>
    if status == 507 then return .kept o reason
    else if status < 500 then
      p.unqueueLocked o
      return .dropped o reason
    else throw (IO.userError reason)

/-- Post the outbox, oldest first, until it is empty or the server cannot be reached (thrown, the
    rest kept for next time). The caller holds the lock. -/
def flushOutbox (p : Profile) (srv : Remote.Server) (report : Posted → IO Unit) : IO Unit := do
  for o in (← p.loadState).outbox do
    report (← postQueued p srv o)

/-- Send `body` to `c`: first what the outbox holds, then the new message, which is composed and
    saved in the outbox (with its number) before it is posted. Its id on the server. The caller holds
    the lock. -/
def sendQueued (p : Profile) (srv : Remote.Server) (me : SecretKeyBlock) (c : Contact) (body : List UInt8)
    (report : Posted → IO Unit) : IO Nat := do
  flushOutbox p srv report
  let o ← p.queueLocked me c body
  let r ← try postQueued p srv o
    catch e => throw (IO.userError s!"{e}; the message is kept, and will be sent by the next send, inbox or chat")
  match r with
  | .sent _ id => return id
  | .dropped _ reason => throw (IO.userError s!"not sent: {reason}")
  | .kept _ reason =>
    throw (IO.userError s!"not sent yet: {reason}; the message is kept, and will be sent by the next send, inbox or chat")

/-- How the outbox's earlier messages are reported by `send` and `inbox`. -/
def showPosted : Posted → IO Unit
  | .sent o id => Out.say s!"sent message {o.seq + 1} to '{o.name}', kept from before (message {id} on the server)"
  | .dropped o reason =>
    Out.warn s!"message {o.seq + 1} to '{o.name}' dropped from the outbox: {reason}"
  | .kept o reason =>
    Out.warn s!"message {o.seq + 1} to '{o.name}' still in the outbox: {reason}"

namespace Commands

/-- A server, and how its TLS key is checked (as given, to be saved by `register`). -/
structure Resolved where
  srv : Remote.Server
  pin : Option String
  ca : Option String

/-- The server: `--server`, else the one the profile registered with; for `https://`, checked by
    `--server-pin` or `--server-ca`, else by what was saved with that server. -/
def resolve (o : Opts) (p : Profile) : IO Resolved := do
  let cfg ← p.loadServerConfig
  let some url := o.server <|> cfg.server
    | throw (IO.userError "no server: give --server URL (or register first: lean-chat register NAME --server URL)")
  let srv ← orFail "the server URL" (Remote.Server.parse url)
  let saved := cfg.server == some (toString srv.url)
  let given := o.serverPin.isSome || o.serverCa.isSome
  let (pin, ca) := if given then (o.serverPin, o.serverCa)
    else if saved then (cfg.pin, cfg.ca) else (none, none)
  let ca ← match ca with
    | some f => pure (some (← IO.FS.realPath f).toString)
    | none => pure none
  if !srv.url.https && given then
    throw (IO.userError "--server-pin and --server-ca are for https:// servers")
  let trust ← Net.Tls.trustOf pin ca
  if srv.url.https && trust.isNone then
    throw (IO.userError s!"{srv.url} is an https:// server: give the pin of its key (--server-pin 'sha256//…', from its operator) or its CA certificates (--server-ca FILE)")
  return { srv := { srv with http := { srv.http with tls := trust } }, pin, ca }

def resolveServer (o : Opts) (p : Profile) : IO Remote.Server := return (← resolve o p).srv

/-! ## `register` -/

def registerUsage : String :=
  "usage: lean-chat register NAME [--server URL] [--server-pin PIN | --server-ca FILE]\n" ++
  "       (the server, and how its TLS key is checked, are remembered for the other commands)"

def «register» (args : List String) : IO UInt32 :=
  command "register" registerUsage args fun o p => do
    let [name] := o.positional | usageError registerUsage
    unless profileNameOk name do
      throw (IO.userError s!"invalid name '{name}' (letters, digits, '.', '_', '-'; at most 64)")
    let me ← p.loadSecret
    checkOwnKey me
    let r ← resolve o p
    let srv := r.srv
    let fpr := fingerprint me.pub
    match ← Remote.lookup srv name with
    | some u =>
      unless parseFingerprint u.fingerprint == some fpr do
        throw (IO.userError s!"the name '{name}' is already taken on {srv.url} by another key")
      Out.say s!"'{name}' is already registered on {srv.url} with this profile's key"
    | none =>
      let reported ← Remote.register srv name (armorKey me.pub)
      unless parseFingerprint reported == some fpr do
        throw (IO.userError s!"the server reported the fingerprint {reported} for this profile's key, which has {hexOf fpr}: it is misbehaving")
      Out.say s!"registered '{name}' on {srv.url}"
    p.withLock do
      p.saveServerConfig { (← p.loadServerConfig) with server := some (toString srv.url), name := some name,
                                                       pin := r.pin, ca := r.ca }
    Out.say "Your lean-chat fingerprint (give it to your contacts over a channel you trust):"
    Out.sayFingerprint fpr
    Out.say s!"They add you with: lean-chat contact fetch {name} --fingerprint '<this fingerprint>'"
    return 0

/-! ## Updates from the server -/

/-- Look the contact up on the server under the name it was fetched under, and apply what is
    published there: rotation notices, oldest first, then revocations. The new contacts, and what
    changed. -/
def updateContact (srv : Remote.Server) (cs : List Contact) (c : Contact) (now : Nat) :
    IO (List Contact × List String) := do
  let some name := c.serverName | return (cs, [])
  let some u ← Remote.lookup srv name | return (cs, [])
  let mut cs := cs
  let mut said : Array String := #[]
  for text in u.rotations do
    match readNoticeFile text with
    | .error e => said := said.push s!"ignored a rotation notice for '{name}' from the server: {e}"
    | .ok (notice, k) =>
      match applyRotation cs notice text k now with
      | .ok (.applied cs' m) | .ok (.conflict cs' m) => cs := cs'; said := said.push m
      | .ok _ => pure ()
      | .error e => said := said.push s!"ignored a rotation notice for '{name}' from the server: {e}"
  for r in u.revocations do
    match readRevocation r.toUTF8 with
    | .error e => said := said.push s!"ignored a revocation for '{name}' from the server: {e}"
    | .ok sig =>
      match applyRevocation cs sig with
      | .ok (cs', s) => cs := cs'; said := said ++ s.toArray
      | .error _ => pure ()
  return (cs, said.toList)

/-- `updateContact` for the contacts fetched from the server (or only `only`), saving the contacts if
    anything changed. What changed. The caller holds the lock. -/
def updateContacts (p : Profile) (srv : Remote.Server) (only : Option String := none) :
    IO (List String) := do
  let cs ← p.loadContacts
  let now ← KeyGen.now
  let mut cs' := cs
  let mut said : List String := []
  for c in cs do
    if only.all (· == c.name) then
      let (cs'', s) ← updateContact srv cs' c now
      cs' := cs''
      said := said ++ s
  unless said.isEmpty do p.saveContacts cs'
  return said

/-! ## `contact fetch` -/

/-- The last group of four hex digits of a fingerprint, as `showFingerprint` shows it. -/
def lastGroup (f : List UInt8) : String :=
  (((showFingerprint f).splitOn " ").filter (· ≠ "")).getLast?.getD ""

/-- Whether the user typed the fingerprint's last group (any case, spaces around ignored). -/
def lastGroupMatches (f : List UInt8) (typed : String) : Bool :=
  let g := lastGroup f
  g ≠ "" && typed.trimAscii.toString.toUpper == g.toUpper

/-- Fetch `name`'s key from the server and pin it, if its fingerprint is confirmed. -/
def contactFetch (o : Opts) (p : Profile) (name : String) : IO UInt32 := do
  checkContactName name
  let srv ← resolveServer o p
  if (← p.loadContacts).any (·.name == name) then
    let said ← p.withLock (updateContacts p srv (some name))
    if said.isEmpty then Out.say s!"'{name}' is up to date"
    Out.sayAll said
    return 0
  let some u ← Remote.lookup srv name
    | throw (IO.userError s!"{srv.url} knows no user named '{name}'")
  let source := s!"the key {srv.url} sent for '{name}'"
  let key ← orFail source (readKeyBlock (Bytes.ofString u.publicKey))
  discard <| orFail s!"{source} cannot be used" (checkKey key (← KeyGen.now))
  let fpr := fingerprint key
  unless parseFingerprint u.fingerprint == some fpr do
    throw (IO.userError s!"the server's answer is inconsistent: {source} does not have the fingerprint it reported")
  match o.fingerprint with
  | some typed =>
    checkTypedFingerprint typed fpr source
    pinContact p name key (some name)
    return 0
  | none =>
    -- D25: the key's user IDs first (quoted: whoever made the key chose them), the fingerprint last,
    -- and the user types its last group, so the fingerprint is read, not just agreed to.
    Out.warn s!"{srv.url} sent this key for '{name}':"
    for (uid, _) in key.userIds do Out.warn s!"user ID: {userIdText uid}"
    Out.warn "lean-chat fingerprint:"
    Out.warnFingerprint fpr
    if ← (← IO.getStdin).isTty then
      let answer ← Out.ask s!"If this is exactly the fingerprint {name} gave you over a channel you trust (in person, by phone), type its last group of four to pin it: "
      if lastGroupMatches fpr answer then
        pinContact p name key (some name)
        return 0
      Out.warn "That is not the fingerprint's last group. Nothing pinned."
      return 1
    else
      Out.warn "The server is not trusted. Nothing pinned. Ask the contact for their lean-chat fingerprint"
      Out.warn "over a channel you trust (in person, by phone), then run:"
      Out.warn s!"lean-chat contact fetch {name} --fingerprint '<the fingerprint they gave you>'"
      return 1

/-- `contact`, with `contact fetch` added to the offline subcommands. -/
def contactWithFetch (args : List String) : IO UInt32 :=
  match parseOpts args with
  | .ok { positional := "fetch" :: _, .. } =>
    command "contact" contactUsage args fun o p => do
      match o.positional with
      | ["fetch", name] => contactFetch o p name
      | _ => usageError contactUsage
  | _ => contact args

/-! ## `send` and `inbox` -/

def sendUsage : String :=
  "usage: lean-chat send NAME [TEXT...] [--server URL]   (the text is read from stdin if not given)"

def send (args : List String) : IO UInt32 :=
  command "send" sendUsage args fun o p => do
    match o.positional with
    | name :: words =>
      let srv ← resolveServer o p
      let me ← p.loadSecret
      -- Look for the contact's rotation or revocation first. If the server cannot be reached, go on:
      -- the message waits in the outbox, and a server can always withhold updates anyway.
      try
        Out.sayAll (← p.withLock (updateContacts p srv (some name)))
      catch e =>
        Out.warn s!"could not look for updates to '{name}' on the server: {e}"
      let c ← findContact p name
      let body ← if words.isEmpty then pure (dropFinalNewline (Bytes.toList (← readStdin)))
        else pure (Bytes.toList (Bytes.ofString (" ".intercalate words)))
      checkKeys me c
      let id ← p.withLock (sendQueued p srv me c body showPosted)
      Out.say s!"sent to '{name}' (message {id} on {srv.url})"
      return 0
    | [] => usageError sendUsage

def inboxUsage : String := "usage: lean-chat inbox [--server URL]"

def showFetched : Fetched → IO Unit
  | .delivered _ d => showDelivered d
  | .held id sender expected got =>
    Out.warn s!"message {id} from the server held: message {got + 1} from {sender}, before message {expected + 1}"
  | .rejected id r => Out.warn s!"message {id} from the server rejected (not shown): {r}"
  | .heldRejected sender seq r =>
    Out.warn s!"held message {seq + 1} from {sender} rejected when its turn came (not shown): {r}"

/-- Read the mailboxes of all the profile's keys, current first, then the former ones; each key's
    messages go to its own streams (D26). What is still held, for all keys, at the end. The caller
    holds the lock. -/
def receiveAllKeys (p : Profile) (srv : Remote.Server) (report : Fetched → IO Unit) : IO InboxResult := do
  let me ← p.loadSecret
  let mut r ← receiveHeld p srv report (key := some me)
  for k in ← p.loadFormerSecrets do
    let r' ← receiveHeld p srv report (key := some k)
    r := { r with delivered := r.delivered + r'.delivered, held := r.held + r'.held,
                  rejected := r.rejected + r'.rejected }
  return { r with waiting := heldReport (← p.loadContacts) (fingerprint me.pub) (← p.loadState) }

def inbox (args : List String) : IO UInt32 :=
  command "inbox" inboxUsage args fun o p => do
    unless o.positional.isEmpty do return ← usageError inboxUsage
    let srv ← resolveServer o p
    let r ← p.withLock do
      Out.sayAll (← p.expireFormer (← KeyGen.now))
      Out.sayAll (← updateContacts p srv)
      flushOutbox p srv showPosted
      receiveAllKeys p srv showFetched
    if r.delivered == 0 && r.rejected == 0 && r.held == 0 then Out.say "no new messages"
    Out.warnAll r.waiting
    if r.rejected > 0 then
      Out.warn s!"{r.rejected} message(s) rejected; the server, or someone using it, sent messages that fail the checks"
      return 1
    return 0

/-! ## `revoke` and `rotate` -/

def revokeUsage : String :=
  "usage: lean-chat revoke [--reason compromised|superseded|retired|none] [--text TEXT] [-o FILE]\n" ++
  "       lean-chat revoke --certificate FILE   (publish a certificate made ahead, for a lost key)"

def reasonCode : String → Option UInt8
  | "compromised" => some RevocationReason.compromised
  | "superseded" => some RevocationReason.superseded
  | "retired" => some RevocationReason.retired
  | "none" => some RevocationReason.noReason
  | _ => none

/-- Publish to the server the profile registered with, if any: `post` with the registered name.
    Whether it was published; if not, the warning ends with `retry`, how to try again. -/
def publish (o : Opts) (p : Profile) (what retry : String) (post : Remote.Server → String → IO String) :
    IO Bool := do
  let cfg ← p.loadServerConfig
  let some name := cfg.name
    | Out.say s!"not registered with a server: give the {what} to your contacts"; return false
  try
    let srv ← resolveServer o p
    discard <| post srv name
    Out.say s!"published the {what} for '{name}' on {srv.url}"
    return true
  catch e =>
    Out.warn s!"the {what} was not published: {e}; {retry}"
    return false

def «revoke» (args : List String) : IO UInt32 :=
  command "revoke" revokeUsage args fun o p => do
    unless o.positional.isEmpty do return ← usageError revokeUsage
    let sig ← match o.certificate with
      | some file => orFail file (readRevocation (← IO.FS.readBinFile file))
      | none =>
        let some code := reasonCode (o.reason.getD "compromised")
          | throw (IO.userError "--reason must be compromised, superseded, retired or none")
        p.withLock do
          let me ← p.loadSecret
          match revocationOf me.pub with
          | some sig => pure sig
          | none =>
            let sig ← orFail "cannot revoke the key"
              (me.revoke (← KeyGen.now) code (Bytes.toList (Bytes.ofString (o.text.getD ""))))
            p.replaceSecret { me with pub := me.pub.addRevocation sig }
            Out.say s!"this profile's key is {revocationLine sig}: nothing more is sent with it"
            pure sig
    let cert := armorRevocation sig
    let retry := if o.certificate.isSome then "run the same command again to retry"
      else "run lean-chat revoke again to retry (it publishes the same revocation)"
    discard <| publish o p "revocation" retry fun srv name => Remote.postRevocation srv name cert
    writeOut o.output cert
    return 0

def rotateUsage : String :=
  "usage: lean-chat rotate [USERID] [-o FILE] [--keep-former]   (a new key for this profile, named by the old one)\n" ++
  "       lean-chat rotate --republish   (publish the notices the server has not acknowledged)\n" ++
  "       the old key is kept in former/ for 30 days, to read messages on their way (--keep-former: for good)"

/-- The rotation notices from the key `held` to the profile's key, oldest first: the unpublished
    ones from `held` on; otherwise (a notice lost, or a rotation made before Stage 51) notices signed
    again by the former keys, each naming the key it named before (recorded with it; for a key rotated
    away before Stage 51, the next key rotated away, or the current one), so a key still names one
    successor (D31). -/
def noticeChain (p : Profile) (name : String) (held : List UInt8) (now : Nat) : IO (List String) := do
  let me ← p.loadSecret
  let pending := (← p.loadPendingRotations).filterMap fun t => do
    let (n, _) ← (readNoticeFile t).toOption
    let r ← (Rotation.decode n.literal.data).toOption
    pure (r.oldFpr, t)
  if let some i := pending.findIdx? (·.1 == held) then return (pending.drop i).map (·.2)
  let former ← (← p.loadFormerSecrets).mapM fun k => do pure (k, ← p.loadFormerInfo (fingerprint k.pub))
  let ordered := (former.mergeSort (fun a b => a.2.rotated ≤ b.2.rotated)).map (·.1) ++ [me]
  let keyOf (f : List UInt8) : Option SecretKeyBlock := ordered.find? (fingerprint ·.pub == f)
  let next (k : SecretKeyBlock) : Option SecretKeyBlock :=
    match (former.find? (fingerprint ·.1.pub == fingerprint k.pub)).bind (·.2.successor) with
    | some s => keyOf s
    | none => (ordered.dropWhile (fingerprint ·.pub != fingerprint k.pub)).tail.head?
  let some start := keyOf held
    | throw (IO.userError s!"the server holds a key for '{name}' ({hexOf (held.take 8)}…) that this profile does not have (any more): ask its operator to rebind the name (lean-chat-server rebind)")
  let mut chain : Array String := #[]
  let mut k := start
  for _ in [0:ordered.length] do
    if fingerprint k.pub == fingerprint me.pub then return chain.toList
    let some k' := next k
      | break
    let n ← orFail "cannot sign the rotation notice" (k.rotateTo k'.pub now)
    chain := chain.push (renderNoticeFile n k'.pub)
    k := k'
  throw (IO.userError s!"cannot link the key the server holds for '{name}' to this profile's key through its former keys")

/-- `rotate --republish` (Stage 51, D31): bring the server from the key it holds for the profile's name
    to the profile's key, one notice at a time. -/
def republish (o : Opts) (p : Profile) : IO UInt32 := do
  let some name := (← p.loadServerConfig).name
    | throw (IO.userError "this profile is not registered with a server: there is nothing to republish")
  let srv ← resolveServer o p
  let some u ← Remote.lookup srv name
    | throw (IO.userError s!"{srv.url} knows no user named '{name}'")
  let some held := parseFingerprint u.fingerprint
    | throw (IO.userError s!"{srv.url} sent a malformed fingerprint for '{name}'")
  p.withLock do
    let me ← p.loadSecret
    if held == fingerprint me.pub then
      p.savePendingRotations []
      Out.say s!"{srv.url} already has this profile's key for '{name}': nothing to republish"
      return 0
    let chain ← noticeChain p name held (← KeyGen.now)
    for text in chain do
      discard <| Remote.postRotation srv name text
    p.savePendingRotations []
    Out.say s!"published {chain.length} rotation notice(s) for '{name}' on {srv.url}"
    return 0

def «rotate» (args : List String) : IO UInt32 :=
  command "rotate" rotateUsage args fun o p => do
    if o.republish then
      unless o.positional.isEmpty && o.output.isNone && !o.keepFormer do return ← usageError rotateUsage
      return ← republish o p
    let registered := (← p.loadServerConfig).name.isSome
    let text ← p.withLock do
      unless (← p.loadPendingRotations).isEmpty do
        throw (IO.userError "the notice of the last rotation is not published yet, so contacts who use the server have not moved: run lean-chat rotate --republish first")
      let old ← p.loadSecret
      checkOwnKey old
      let st ← p.loadState
      unless st.outbox.isEmpty do
        throw (IO.userError s!"the outbox holds {st.outbox.length} message(s) composed with the current key: send them first (lean-chat inbox)")
      let userId ← match o.positional with
        | [u] => pure (Bytes.toList (Bytes.ofString u))
        | [] => match old.pub.userIds.head? with
          | some (u, _) => pure u
          | none => throw (IO.userError "the current key has no user ID: give one")
        | _ => throw (IO.userError rotateUsage)
      let new ← KeyGen.generateIO userId
      let now ← KeyGen.now
      let notice ← orFail "cannot sign the rotation notice" (old.rotateTo new.pub now)
      let text := renderNoticeFile notice new.pub
      p.saveFormerSecret old
      p.saveFormerInfo (fingerprint old.pub) { rotated := now, keep := o.keepFormer, successor := fingerprint new.pub }
      p.replaceSecret new
      -- After the key: a notice is never pending for a key the profile does not hold.
      if registered then p.savePendingRotations [text]
      p.saveSent { st with sent := {} }
      Out.say (s!"new key for profile '{p.name}'; the old one is kept in {p.formerDir} to read messages still on their way" ++
        (if o.keepFormer then "" else ", for 30 days"))
      writeRevocationAhead p new
      printIdentity p new
      pure text
    if ← publish o p "rotation notice"
        "it is kept: run lean-chat rotate --republish to retry (lean-chat rotate refuses until it is published)"
        (fun srv name => Remote.postRotation srv name text) then
      p.withLock (p.savePendingRotations [])
    writeOut o.output text
    return 0

end Commands

end LeanChat.Client
