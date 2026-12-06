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
  - `send`: an honest user runs **`Concrete.compose`** to a contact it has pinned;
  - `recv`: an honest user runs **`Concrete.receive`** on any bytes, with its pinned contacts and a
    seen-set holding everything it has delivered (what `Client.accept` keeps: see
    `Security.accept_exec`);
  - `outside`: an honest user's key signs anything, in any context, outside lean-chat (as with gpg).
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
  /-- What each user has pinned. -/
  contacts : Fpr → Contacts

/-- What happens in a run, on bytes. -/
inductive CEvent where
  /-- Bytes on the network: the attacker sees them. -/
  | wire (x : List UInt8)
  /-- A signature that user `a`'s key made outside lean-chat. -/
  | outside (a : Fpr) (sig : Signature)
  /-- Honest `a` composed body `body`, with id `id`, for `b`. -/
  | sent (a b : Fpr) (id : List UInt8) (time : Nat) (body : List UInt8)
  /-- Honest `b`'s client accepted and displayed a message as from `a`. -/
  | delivered (b a : Fpr) (id : List UInt8) (time : Nat) (body : List UInt8)
  deriving DecidableEq

/-- Whether `b` has delivered id `n` from `a` in the run. -/
def Delivered (evs : List CEvent) (b a : Fpr) (n : List UInt8) : Prop :=
  ∃ time t, CEvent.delivered b a n time t ∈ evs

/-- The runs of a deployment. -/
inductive Exec (w : World) : List CEvent → Prop
  | nil : Exec w []
  | net {evs : List CEvent} {x : List UInt8} : Exec w evs → Exec w (.wire x :: evs)
  | send {evs : List CEvent} {A B : Fpr} {skA : SecretKeyBlock} {pkB : KeyBlock} {id : List UInt8}
      {time : Nat} {rnd : EncryptionRandomness} {body x : List UInt8} :
      Exec w evs → w.honest A → w.secretKey A = some skA → (w.contacts A).lookup B = some pkB →
      Concrete.compose skA pkB id time rnd body = .ok x →
      Exec w (.wire x :: .sent A B id time body :: evs)
  | recv {evs : List CEvent} {B : Fpr} {skB : SecretKeyBlock} {seen : SeenSet} {x : List UInt8}
      {e : ByteEnvelope} :
      Exec w evs → w.honest B → w.secretKey B = some skB →
      (∀ A n, Delivered evs B A n → seen.contains A n = true) →
      Concrete.receive skB (w.contacts B) seen x = .ok e →
      Exec w (.delivered B e.fromFpr e.msgId e.timestamp e.body :: evs)
  | outside {evs : List CEvent} {A : Fpr} {sk : SecretKeyBlock} {seed : Crypto.Ed25519.Seed}
      {sigType hashAlgo : UInt8} {hashed unhashed : List RawSubpacket} {data : List UInt8}
      {sig : Signature} :
      Exec w evs → w.honest A → w.secretKey A = some sk →
      (BytesN.ofBytes? (Bytes.ofList sk.primarySecret) : Option Crypto.Ed25519.Seed) = some seed →
      OpenPGP.sign seed sigType hashAlgo hashed unhashed data = some sig →
      Exec w (.outside A sig :: evs)

/-- The events the theorems are about: `sent` and `delivered`. -/
def CEvent.obs : CEvent → Option CEvent
  | .sent a b n time t => some (.sent a b n time t)
  | .delivered b a n time t => some (.delivered b a n time t)
  | _ => none

/-- The sender and id of a `sent` event. -/
def CEvent.sentId : CEvent → Option (Fpr × List UInt8)
  | .sent a _ n _ _ => some (a, n)
  | _ => none

/-- Whether an event is `b`'s delivery of id `n` from `a` (as `Model.isDeliveryOf`). -/
def CEvent.isDeliveryOf (b a : Fpr) (n : List UInt8) : CEvent → Bool
  | .delivered b' a' n' _ _ => decide (b' = b ∧ a' = a ∧ n' = n)
  | _ => false

/-- How symbolic agents, ids and texts are realised as bytes. -/
structure Concretization where
  agent : Model.Agent → Fpr
  nonce : Nat → List UInt8
  text : Nat → List UInt8

/-- The symbolic agents whose keys the attacker has. -/
def Concretization.bad (γ : Concretization) (w : World) : Model.Set Model.Agent :=
  fun a => w.leaked (γ.agent a)

/-- A symbolic `sent` or `delivered` event, on bytes. -/
def Concretization.obs (γ : Concretization) : Model.Event → Option CEvent
  | .sent a b n time t => some (.sent (γ.agent a) (γ.agent b) (γ.nonce n) time (γ.text t))
  | .delivered b a n time t => some (.delivered (γ.agent b) (γ.agent a) (γ.nonce n) time (γ.text t))
  | _ => none

end LeanChat.Security
