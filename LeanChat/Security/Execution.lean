import LeanChat.Client.State
import LeanChat.Model.Trace

/-!
# The deployed system, as runs over bytes (`docs/PLAN.md` §6.4, Stage 30)

The symbolic theorems (`Model.Confidentiality`, `Model.Authenticity`) are about `Model.Trace`. This
module describes what they are meant to cover: runs of the **concrete** client code, on bytes,
against an attacker who controls the network and the server. It states no assumption. The
assumptions that connect the two worlds are in `LeanChat.Trust.Assumptions`.

* A `World` is a deployment: each user's secret key, under the lean-chat fingerprint of its public
  key (D7); who runs lean-chat as intended (`honest`); whose secret keys the attacker has
  (`leaked`); what each user has pinned.
* `Exec w` are the runs, as lists of events (newest first), like `Model.Run`:
  - `net`: the attacker puts any bytes on the wire;
  - `send`: an honest user runs **`Concrete.compose`** to a contact it has pinned, numbering it with
    how many messages it sent that contact before (`sentCount`, D8);
  - `recv`: an honest user runs **`Concrete.receive`** on any bytes, at any clock reading, with its
    pinned contacts and
    counters giving, for each sender, the number of messages it has delivered from it (`nextOf`:
    what `Client.State.next` reads from the inbox, see `Security.accept_exec`). The bytes are those
    of the `wire` event just before (Stage 53): the attacker hands them over, and the run records
    what was accepted, which the cryptographic assumption (`Trust.DolevYao.NoForgery`) is about;
  - `outside`: an honest user's key signs anything, in any context, outside lean-chat (as with gpg);
  - `skip`: an honest user gives up on messages from a sender that never arrived, moving the number
    it expects forward (what `lean-chat skip` does, see `Security.skip_exec`);
  - `rotate`: an honest user's key names its successor, another key of the deployment that the same
    person owns (Stage 45), in a rotation notice (`rotateTo`), whose bytes go on the wire (Stage 44,
    `docs/PLAN.md` §10.4); a key names one successor, so it may sign its notice again but never name
    another key (Stage 51, D31);
  - `adopt`: an honest user's client moves its pin of a key to the successor a rotation notice
    names, the notice verifying under the pinned key (`verifyRotation`);
  - `unpin`: an honest user's client stops using a pin: a revocation recorded, a suspension (D23),
    or a contact removed;
  - `pin` (Stage 56, D43): an honest user's client pins a key out of band, during the run: a contact
    added, or pinned again after a suspension. Any key: the user may have been fooled, and
    `keyBinding` is the assumption that they were not.
* **Pins are part of the run** (Stage 44): `pinsOf w evs b` is what `b` has pinned after `evs`, the
  pins made out of band (`w.contacts b`) as `adopt`, `unpin` and `pin` steps changed them. A user's
  own rotation carries its pins: after `rotated A A'`, the new key has the pins of `A` (Stage 56,
  D44), so `pinsOf` is computed for all keys together. `send` and `recv` use it. Every key is a key
  of the deployment (the attacker's keys belong to leaked users), so an adopted pin is the key of its
  fingerprint. `pinChain evs b f` is where `b`'s pin of `f` came from: the keys it was adopted from,
  back to the out-of-band pin it started from.
* A `Concretization` maps the symbolic model's agents, ids and texts to fingerprints and bytes.
  Several symbolic texts may map to the same bytes: two messages saying "hello" are distinct
  messages.
-/

namespace LeanChat.Security

open LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete

/-- Users are named by their lean-chat fingerprint. -/
abbrev Fpr := List UInt8

/-- A deployment of lean-chat. -/
structure World where
  /-- Each user's secret key, under its fingerprint. -/
  secretKey : Fpr → Option SecretKeyBlock
  /-- Keys are filed under their own fingerprints. -/
  named : ∀ f sk, secretKey f = some sk → Concrete.fingerprint sk.pub = f
  /-- The users who run lean-chat as intended. -/
  honest : Fpr → Prop
  /-- The users whose secret keys the attacker has. -/
  leaked : Fpr → Prop
  /-- What each user has pinned out of band. -/
  contacts : Fpr → Contacts
  /-- Whose each key is: the person holding it (Stage 45). A person may have several keys over
      time, one after another by rotation. -/
  owner : Fpr → Nat

/-- What happens in a run, on bytes. -/
inductive CEvent where
  /-- Bytes on the network: the attacker sees them. -/
  | wire (x : List UInt8)
  /-- A signature that user `a`'s key made outside lean-chat. -/
  | outside (a : Fpr) (sig : Signature)
  /-- Honest `a` composed body `body`, with id `id` and sequence number `seq`, for `b`. -/
  | sent (a b : Fpr) (id : List UInt8) (seq : Nat) (time : Nat) (body : List UInt8)
  /-- Honest `b`'s client accepted and displayed a message as from `a`, its clock reading `at`. -/
  | delivered (b a : Fpr) (id : List UInt8) (seq : Nat) (time : Nat) (body : List UInt8) («at» : Nat)
  /-- Honest `b` gave up on the messages from `a` numbered below `upto` that never arrived. -/
  | skipped (b a : Fpr) (upto : Nat)
  /-- Honest `a`'s key named its successor `a'` in a rotation notice. -/
  | rotated (a a' : Fpr)
  /-- Honest `b`'s client moved its pin of `a` to `a'`, by a rotation notice. -/
  | adopted (b a a' : Fpr)
  /-- Honest `b`'s client stopped using its pin of `a`. -/
  | unpinned (b a : Fpr)
  /-- Honest `b`'s client pinned key `k` under fingerprint `f`, out of band (Stage 56, D43). -/
  | pinned (b f : Fpr) (k : KeyBlock)
  deriving DecidableEq

/-- How an event changes the number `b` expects next from `a` (as `Model.nextStep`). -/
def CEvent.nextStep (b a : Fpr) (n : Nat) : CEvent → Nat
  | .delivered b' a' _ _ _ _ _ => if b' = b ∧ a' = a then n + 1 else n
  | .skipped b' a' j => if b' = b ∧ a' = a then j else n
  | _ => n

/-- The number `b` expects next from `a` in the run: how many messages from `a` it has delivered,
    from its last skip on. -/
def nextOf : List CEvent → Fpr → Fpr → Nat
  | [], _, _ => 0
  | ev :: evs, b, a => ev.nextStep b a (nextOf evs b a)

/-- A message as the ordering theorems see it: id, number, signed time, body. -/
abbrev Item := List UInt8 × Nat × Nat × List UInt8

/-- The `sent` event `ev` if it is from `a` to `b`. -/
def CEvent.sentBy (a b : Fpr) : CEvent → Option Item
  | .sent a' b' n q time t => if a' = a ∧ b' = b then some (n, q, time, t) else none
  | _ => none

/-- The `delivered` event `ev` if it is `b`'s delivery from `a`. -/
def CEvent.deliveredFrom (b a : Fpr) : CEvent → Option Item
  | .delivered b' a' n q time t _ => if b' = b ∧ a' = a then some (n, q, time, t) else none
  | _ => none

/-- What `a` sent to `b` in the run, oldest first. -/
def sentSeq (evs : List CEvent) (a b : Fpr) : List Item := evs.reverse.filterMap (CEvent.sentBy a b)

/-- What `b` delivered as from `a` in the run, oldest first. -/
def deliveredSeq (evs : List CEvent) (b a : Fpr) : List Item :=
  evs.reverse.filterMap (CEvent.deliveredFrom b a)

/-- How many messages `a` has sent to `b` in the run: the number its next one carries (D8). -/
def sentCount (evs : List CEvent) (a b : Fpr) : Nat := (sentSeq evs a b).length

/-- The key of `f` in the deployment, as a pin: none if `f` is no user's key. -/
def World.pin (w : World) (f : Fpr) : Contacts :=
  match w.secretKey f with
  | some sk => [(f, sk.pub)]
  | none => []

/-- How an event changes what `b` has pinned, from what every key had pinned before it (`pins`).
    An adoption or a pin replaces any earlier pin of the same fingerprint. A user's own rotation
    gives the new key the old key's pins (Stage 56, D44). -/
def CEvent.pinStep (w : World) (pins : Fpr → Contacts) (b : Fpr) : CEvent → Contacts
  | .adopted b' a a' =>
    if b' = b then (pins b).filter (fun p => p.1 != a && p.1 != a') ++ w.pin a' else pins b
  | .unpinned b' a => if b' = b then (pins b).filter (·.1 != a) else pins b
  | .pinned b' f k => if b' = b then (pins b).filter (·.1 != f) ++ [(f, k)] else pins b
  | .rotated a a' => if a' = b then pins a else pins b
  | _ => pins b

/-- What `b` has pinned after the run `evs`: its out-of-band pins, as the run changed them. -/
def pinsOf (w : World) : List CEvent → Fpr → Contacts
  | [], b => w.contacts b
  | ev :: evs, b => ev.pinStep w (pinsOf w evs) b

/-- **Where `b`'s pin of `f` came from** (Stage 56): the keys it was adopted from, the latest first,
    back to the out-of-band pin it started from (in `w.contacts`, or a `pinned` event, which ends
    the chain). Through a user's own rotation, the chain is that of the old key's pin. -/
def pinChain : List CEvent → Fpr → Fpr → List Fpr
  | [], _, _ => []
  | .adopted b' a a' :: evs, b, f => if b' = b ∧ a' = f then a :: pinChain evs b a else pinChain evs b f
  | .pinned b' f' _ :: evs, b, f => if b' = b ∧ f' = f then [] else pinChain evs b f
  | .rotated a a' :: evs, b, f => if a' = b then pinChain evs a f else pinChain evs b f
  | _ :: evs, b, f => pinChain evs b f

/-- `k` was pinned under `f` by `b` out of band: initially, or by a `pinned` event of `evs`. -/
def PinnedOutOfBand (w : World) (evs : List CEvent) (b f : Fpr) (k : KeyBlock) : Prop :=
  (f, k) ∈ w.contacts b ∨ CEvent.pinned b f k ∈ evs

/-- The runs of a deployment. -/
inductive Exec (w : World) : List CEvent → Prop
  | nil : Exec w []
  | net {evs : List CEvent} {x : List UInt8} : Exec w evs → Exec w (.wire x :: evs)
  | send {evs : List CEvent} {A B : Fpr} {skA : SecretKeyBlock} {pkB : KeyBlock} {id : List UInt8}
      {seq time : Nat} {rnd : EncryptionRandomness} {body x : List UInt8} :
      Exec w evs → w.honest A → w.secretKey A = some skA → (pinsOf w evs A).lookup B = some pkB →
      seq = sentCount evs A B →
      Concrete.compose skA pkB id seq time rnd body = .ok x →
      Exec w (.wire x :: .sent A B id seq time body :: evs)
  | recv {evs : List CEvent} {B : Fpr} {skB : SecretKeyBlock} {next : Fpr → Nat} {x : List UInt8}
      {e : ByteEnvelope} {now : Nat} :
      Exec w evs → evs.head? = some (.wire x) → w.honest B → w.secretKey B = some skB →
      (∀ A, next A = nextOf evs B A) →
      Concrete.receive skB (pinsOf w evs B) now next x = .ok e →
      Exec w (.delivered B e.fromFpr e.msgId e.seq e.timestamp e.body now :: evs)
  | outside {evs : List CEvent} {A : Fpr} {sk : SecretKeyBlock} {seed : Crypto.Ed25519.Seed}
      {sigType hashAlgo : UInt8} {hashed unhashed : List RawSubpacket} {data : List UInt8}
      {sig : Signature} :
      Exec w evs → w.honest A → w.secretKey A = some sk →
      (BytesN.ofBytes? (Bytes.ofList sk.primarySecret) : Option Crypto.Ed25519.Seed) = some seed →
      OpenPGP.sign seed sigType hashAlgo hashed unhashed data = some sig →
      Exec w (.outside A sig :: evs)
  | skip {evs : List CEvent} {B A : Fpr} {j : Nat} :
      Exec w evs → w.honest B → nextOf evs B A < j → Exec w (.skipped B A j :: evs)
  | rotate {evs : List CEvent} {A A' : Fpr} {skA skA' : SecretKeyBlock} {time : Nat} {m : SignedMessage} :
      Exec w evs → w.honest A → w.secretKey A = some skA → w.secretKey A' = some skA' → A' ≠ A →
      w.owner A' = w.owner A → skA.rotateTo skA'.pub time = .ok m →
      (∀ A'', CEvent.rotated A A'' ∈ evs → A'' = A') →
      Exec w (.wire m.serialize :: .rotated A A' :: evs)
  | adopt {evs : List CEvent} {B A A' : Fpr} {kA : KeyBlock} {skA' : SecretKeyBlock} {m : SignedMessage}
      {r : Rotation} :
      Exec w evs → w.honest B → (pinsOf w evs B).lookup A = some kA → w.secretKey A' = some skA' →
      A' ≠ A → verifyRotation kA skA'.pub m = .ok r →
      Exec w (.adopted B A A' :: evs)
  | unpin {evs : List CEvent} {B A : Fpr} :
      Exec w evs → w.honest B → Exec w (.unpinned B A :: evs)
  /-- An out-of-band pin, of any key (Stage 56, D43). -/
  | pin {evs : List CEvent} {B f : Fpr} {k : KeyBlock} :
      Exec w evs → w.honest B → Exec w (.pinned B f k :: evs)

/-- The events the theorems are about: `sent`, `delivered`, `skipped`, `rotated` and `adopted`. -/
def CEvent.obs : CEvent → Option CEvent
  | .sent a b n q time t => some (.sent a b n q time t)
  | .delivered b a n q time t now => some (.delivered b a n q time t now)
  | .skipped b a j => some (.skipped b a j)
  | .rotated a a' => some (.rotated a a')
  | .adopted b a a' => some (.adopted b a a')
  | _ => none

/-- The sender and id of a `sent` event. -/
def CEvent.sentId : CEvent → Option (Fpr × List UInt8)
  | .sent a _ n _ _ _ => some (a, n)
  | _ => none

/-- Whether an event is `b`'s delivery of message number `q` from `a` (as `Model.isDeliveryOf`). -/
def CEvent.isDeliveryOf (b a : Fpr) (q : Nat) : CEvent → Bool
  | .delivered b' a' _ q' _ _ _ => decide (b' = b ∧ a' = a ∧ q' = q)
  | _ => false

/-- How symbolic agents, ids and texts are realised as bytes. Sequence numbers and times are
    numbers in both. -/
structure Concretization where
  agent : Model.Agent → Fpr
  nonce : Nat → List UInt8
  text : Nat → List UInt8

/-- The symbolic agents whose keys the attacker has. -/
def Concretization.bad (γ : Concretization) (w : World) : Model.Set Model.Agent :=
  fun a => w.leaked (γ.agent a)

/-- A symbolic `sent`, `delivered`, `skipped` or `adopted` event, or an honest agent's rotation
    notice (`says a spy (rotSig a a')`), on bytes. -/
def Concretization.obs (γ : Concretization) : Model.Event → Option CEvent
  | .sent a b n q time t => some (.sent (γ.agent a) (γ.agent b) (γ.nonce n) q time (γ.text t))
  | .delivered b a n q time t now =>
    some (.delivered (γ.agent b) (γ.agent a) (γ.nonce n) q time (γ.text t) now)
  | .skipped b a j => some (.skipped (γ.agent b) (γ.agent a) j)
  | .adopted b a a' => some (.adopted (γ.agent b) (γ.agent a) (γ.agent a'))
  | .says a .spy (.sign s ⦃.tag .rotate, ⦃.agent a₁, .agent a'⦄⦄) =>
    if s = a ∧ a₁ = a then some (.rotated (γ.agent a) (γ.agent a')) else none
  | _ => none

end LeanChat.Security
