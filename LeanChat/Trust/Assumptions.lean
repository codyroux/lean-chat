import LeanChat.Security.Abstraction

/-!
# The environment and Dolev–Yao assumptions (`docs/PLAN.md` §6.4)

The assumptions the concrete security theorems (`LeanChat.Security`) rest on, besides Lean itself.
Like the primitive contracts (`Trust.Contracts`), each is a `Prop` that theorems take as an explicit
hypothesis, never an axiom; `trust-report` lists them all. `Assumptions` bundles those the theorems
need.

**About the deployment and its users** (`Environment`):
* `keyBinding`: every key pinned out of band is the genuine key of the user it is pinned for:
  initially, and (Stage 56, D43) by every `pin` step of the run. Users compare the lean-chat
  fingerprint out of band (D7); this relies on SHA-256 second-preimage resistance. Keys adopted by
  rotation are not under it: the rotation's signature vouches for them.
* `localSecrecy`: honest users' secret keys are not leaked (OS file permissions).
* `rngFresh`: the ids honest clients generate do not repeat (16 bytes from the OS CSPRNG).
* `signatureDomain`: an honest user's key never makes a signature with a lean-chat tag (chat, or
  rotation) outside lean-chat.
* `localStateIntegrity`: an honest client's state records every message it delivered with a key,
  so the number it expects from each sender at that key is the run's: the inbox is never rolled
  back or deleted, and a key is used from one profile only. Since Stage 47 the state counts per
  (sender, receiving key), so one state holds it for all the keys of a profile at once.
* `sendStateIntegrity`: an honest client's sent counters are the run's: `sent.json` is never rolled
  back, and a key sends from one profile only (Stage 34).
* `contactsIntegrity` (Stage 56, D46): an honest client's contacts are the run's pins of its key,
  by lookup (`contacts.json` changes only through lean-chat's own operations, which
  `Security.Contacts` proves keep it).
* `wellFormedKeys`: honest users' keys are as `lean-chat keygen` makes them (one decryption subkey).
  Only the proved cases of `NoForgery` and the witness use it (Stages 40, 53).

**About cryptography** (`DolevYao`):
* `NoForgery w evs` (Stage 53, D33): in the run `evs`, the bytes each honest client accepted read
  (`Security.readWire`, with the reading of that step, `Security.readingAt`) as a term the attacker
  can build from the symbolic abstraction of the run before that step (`Security.abstract`), after
  inventing the step's fresh values; and each rotation notice a client adopted is one the attacker
  can build.

  It is a property of one run. Stages 39–52 stated it of every run (`ReadDerivable`,
  `RotationDerivable`), which is false: `Exec` lets a client accept any bytes, and a valid forgery
  exists as a byte string even though no one can compute it (red-team round 2, S1). Cryptography
  says such a run happens with negligible probability, not never. So the assumption is now about the
  run the theorems are applied to. A run with a forgery fails it
  (`Security.noForgery_excludes_forgery`), and runs with honest deliveries and rotations satisfy it
  (`Security.assumptions_satisfiable`).

  It cannot be proved in Lean. The justification is the computational-soundness claim: for an
  efficient attacker, with overwhelming probability, the run that happens satisfies it. That rests on
  the security of:
  - Ed25519 (EUF-CMA), the chat and rotation tags keeping signatures made elsewhere apart;
  - ECDH Cv25519 with AES key wrap;
  - SEIPDv1 with a strict MDC check (as authenticated encryption);
  - fresh unpredictable randomness for session keys.

  It also rests on computational-soundness results for Dolev–Yao models, whose simulators read bytes
  in the same way. It takes the data honest users sign outside lean-chat to be known to the attacker,
  which the symbolic `oracle` rule assumes.

  From it, `Security.counterpart` proves that the run has a symbolic counterpart: a `Model.Trace`
  with the same `sent`, `delivered`, `skipped`, `rotated` and `adopted` events, the attacker holding
  exactly the leaked keys (`Security.dolevYaoSound`, with no assumption). Honest sending and
  receiving are proved to simulate (`Security.compose_read`, `Security.receive_read`), not assumed.
-/

namespace LeanChat.Trust

open LeanChat.Security

namespace Environment

/-- **keyBinding**: every key a user pinned out of band, initially or by a `pin` step of the run
    (Stage 56, D43), is the genuine key of the user whose fingerprint it is pinned under. -/
def keyBinding (w : World) (evs : List CEvent) : Prop :=
  ∀ b f k, PinnedOutOfBand w evs b f k → ∃ sk, w.secretKey f = some sk ∧ sk.pub = k

theorem keyBinding_tail {w : World} {ev : CEvent} {evs : List CEvent} (h : keyBinding w (ev :: evs)) :
    keyBinding w evs := fun b f k hp =>
  h b f k (hp.imp id (List.mem_cons_of_mem _))

theorem keyBinding_suffix {w : World} {l evs : List CEvent} (h : keyBinding w evs) (hl : l <:+ evs) :
    keyBinding w l := fun b f k hp =>
  h b f k (hp.imp id fun hm => hl.subset hm)

/-- **contactsIntegrity** (Stage 56, D46): the contacts `cs` of the profile holding key `b` are
    the run's pins of `b`, by lookup (D42), and their names and fingerprints are unique
    (`Client.ContactsWF`): `contacts.json` changes only through lean-chat's own operations, which
    keep it (`Security.Contacts`), and is never rolled back. -/
def contactsIntegrity (w : World) (evs : List CEvent) (b : Fpr) (cs : List Client.Contact) : Prop :=
  Client.ContactsWF cs ∧ ∀ f, (Client.pinned cs).lookup f = (pinsOf w evs b).lookup f

/-- **localSecrecy**: honest users' secret keys are not leaked. -/
def localSecrecy (w : World) : Prop :=
  ∀ f, w.honest f → ¬ w.leaked f

/-- **rngFresh**: no sender uses a message id twice: ids come from the OS CSPRNG. -/
def rngFresh (evs : List CEvent) : Prop :=
  (evs.filterMap CEvent.sentId).Nodup

/-- **signatureDomain**: signatures made outside lean-chat never carry a lean-chat tag: neither the
    chat tag nor (Stage 45) the rotation tag. -/
def signatureDomain (evs : List CEvent) : Prop :=
  ∀ a sig, CEvent.outside a sig ∈ evs → sig.hasChatTag = false ∧ sig.hasRotationTag = false

/-- **localStateIntegrity**: the client state holding key `b` records every message `b` delivered
    in the run, so the number it expects from each sender at key `b` is the run's: its inbox is never
    rolled back or deleted, and the key is used from one profile only. The state counts per
    (sender, receiving key) (D26), so it can hold for every key of a profile at once. -/
def localStateIntegrity (evs : List CEvent) (b : Fpr) (st : Client.State) : Prop :=
  ∀ a, st.next b a = nextOf evs b a

/-- **sendStateIntegrity**: `a`'s client numbers its next message to each contact with how many it
    sent that contact in the run: `sent.json` is never rolled back, and the key sends from one profile
    only. -/
def sendStateIntegrity (evs : List CEvent) (a : Fpr) (st : Client.State) : Prop :=
  ∀ b, st.nextSent b = sentCount evs a b

/-- **wellFormedKeys**: honest users' keys are as `lean-chat keygen` makes them: a consistent
    Ed25519 primary key, and exactly one decryption subkey, a consistent Cv25519 key that the public
    key offers for encryption (`Concrete.SenderOk`, `Concrete.RecipientOk`). Used only to prove
    cases of `NoForgery` (Stages 40, 53). -/
def wellFormedKeys (w : World) : Prop :=
  ∀ f sk, w.honest f → w.secretKey f = some sk →
    Protocol.Concrete.SenderOk sk ∧ ∃ k, Protocol.Concrete.RecipientOk sk k

end Environment

namespace DolevYao

/-- **NoForgery** (Stage 53, D33): in the run `evs`, nothing the attacker could not build was
    accepted.
    * At each delivery: the bytes `x` the client accepted (the `wire` event just before it, which
      `Exec.recv` requires) read, with the receiver's key and the reading of that step, as a term the
      attacker can build from what it has seen in the abstraction of the run before it, once it has
      invented the step's fresh values (`gens`).
    * At each adoption of a rotation notice moving a pin of `A` to `A'`: the term `rotSig A A'` can
      be built from what the attacker has seen.

    A property of one run, not of every run: a run in which the attacker forged a signature, or read
    an encryption, fails it (`Security.noForgery_excludes_forgery`), and runs that satisfy it exist
    (`Security.assumptions_satisfiable`). Cryptography says that, for an efficient attacker, the run
    that happens satisfies it with overwhelming probability. -/
def NoForgery (w : World) : List CEvent → Prop
  | [] => True
  | .delivered b _ _ _ _ _ _ :: .wire x :: evs =>
    (∀ (skB : OpenPGP.SecretKeyBlock) (X : Model.Msg), w.secretKey b = some skB →
      readWire (readingAt w (.wire x :: evs)) skB x = .ok X →
      X ∈ Model.synth (Model.analz (Model.spies (badAgents w)
        (gens (CEvent.wire x :: evs).length ++ abstract (.wire x :: evs))))) ∧
    NoForgery w (.wire x :: evs)
  | .adopted _ a a' :: evs =>
    Model.rotSig (agentOf a) (agentOf a') ∈
      Model.synth (Model.analz (Model.spies (badAgents w) (abstract evs))) ∧
    NoForgery w evs
  | _ :: evs => NoForgery w evs

end DolevYao

/-- **The assumptions of the concrete security theorems**, for a deployment `w` and a run `evs`. -/
structure Assumptions (w : World) (evs : List CEvent) : Prop where
  noForgery : DolevYao.NoForgery w evs
  keyBinding : Environment.keyBinding w evs
  localSecrecy : Environment.localSecrecy w
  signatureDomain : Environment.signatureDomain evs
  rngFresh : Environment.rngFresh evs

end LeanChat.Trust
