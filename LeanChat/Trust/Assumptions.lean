import LeanChat.Security.Execution

/-!
# The environment and Dolev–Yao assumptions (`docs/PLAN.md` §6.4)

The assumptions the concrete security theorems (`LeanChat.Security`) rest on, besides Lean itself.
Like the primitive contracts (`Trust.Contracts`), each is a `Prop` that theorems take as an explicit
hypothesis, never an axiom; `trust-report` lists them all. `Assumptions` bundles those the theorems
need.

**About the deployment and its users** (`Environment`):
* `keyBinding`: every pinned key is the genuine key of the user it is pinned for. Users compare the
  lean-chat fingerprint out of band (D7); this relies on SHA-256 second-preimage resistance.
* `localSecrecy`: honest users' secret keys are not leaked (OS file permissions).
* `rngFresh`: the ids honest clients generate do not repeat (16 bytes from the OS CSPRNG).
* `signatureDomain`: an honest user's key never makes a chat-tagged signature outside lean-chat.
* `localStateIntegrity`: an honest client's state records every message it delivered, so the
  number it expects from each sender is the run's: the inbox is never rolled back or deleted, and
  a key is used from one profile only.
* `sendStateIntegrity`: an honest client's sent counters are the run's: `sent.json` is never rolled
  back, and a key sends from one profile only (Stage 34).

**About cryptography** (`DolevYao`):
* `DolevYaoSound`: every run of the concrete code has a symbolic counterpart: a `Model.Trace`, with
  the attacker holding exactly the leaked keys, whose `sent`, `delivered` and `skipped` events are
  the run's.
  It cannot be proved in Lean: it is justified by the security of Ed25519 (EUF-CMA), of ECDH
  Cv25519 with AES key wrap, and of SEIPDv1 with a strict MDC check (as authenticated encryption),
  with fresh unpredictable randomness for session keys, and by computational-soundness results for
  Dolev–Yao models. The proved codec facts (strict parsing, injective encodings, the envelope inside
  the signature) discharge the parts that are about formats. It also takes the data honest users sign
  outside lean-chat to be known to the attacker, which the symbolic `oracle` rule assumes.
-/

namespace LeanChat.Trust

open LeanChat.Security

namespace Environment

/-- **keyBinding**: every key a user has pinned is the genuine key of the user whose fingerprint it
    is pinned under. -/
def keyBinding (w : World) : Prop :=
  ∀ b f k, (f, k) ∈ w.contacts b → ∃ sk, w.secretKey f = some sk ∧ sk.pub = k

/-- **localSecrecy**: honest users' secret keys are not leaked. -/
def localSecrecy (w : World) : Prop :=
  ∀ f, w.honest f → ¬ w.leaked f

/-- **rngFresh**: no sender uses a message id twice: ids come from the OS CSPRNG. -/
def rngFresh (evs : List CEvent) : Prop :=
  (evs.filterMap CEvent.sentId).Nodup

/-- **signatureDomain**: signatures made outside lean-chat never carry the lean-chat tag. -/
def signatureDomain (evs : List CEvent) : Prop :=
  ∀ a sig, CEvent.outside a sig ∈ evs → sig.hasChatTag = false

/-- **localStateIntegrity**: `b`'s client state records every message `b` delivered in the run, so
    the number it expects from each sender is the run's: its inbox is never rolled back or deleted,
    and the key is used from one profile only. -/
def localStateIntegrity (evs : List CEvent) (b : Fpr) (st : Client.State) : Prop :=
  ∀ a, st.next a = nextOf evs b a

/-- **sendStateIntegrity**: `a`'s client numbers its next message to each contact with how many it
    sent that contact in the run: `sent.json` is never rolled back, and the key sends from one profile
    only. -/
def sendStateIntegrity (evs : List CEvent) (a : Fpr) (st : Client.State) : Prop :=
  ∀ b, st.nextSent b = sentCount evs a b

end Environment

namespace DolevYao

/-- **DolevYaoSound**: every run of the concrete code, in a deployment where pinned keys are genuine,
    honest keys are not leaked and stay out of chat elsewhere, has a symbolic counterpart: a
    `Model.Trace` in which the attacker has exactly the leaked keys, with the same `sent`,
    `delivered` and `skipped` events, in the same order. -/
def DolevYaoSound : Prop :=
  ∀ (w : World) (evs : List CEvent),
    Environment.keyBinding w → Environment.localSecrecy w → Environment.signatureDomain evs →
    Exec w evs →
    ∃ (γ : Concretization) (sevs : List Model.Event),
      Model.Trace (γ.bad w) sevs ∧ evs.filterMap CEvent.obs = sevs.filterMap γ.obs

end DolevYao

/-- **The assumptions of the concrete security theorems**, for a deployment `w` and a run `evs`. -/
structure Assumptions (w : World) (evs : List CEvent) : Prop where
  dolevYao : DolevYao.DolevYaoSound
  keyBinding : Environment.keyBinding w
  localSecrecy : Environment.localSecrecy w
  signatureDomain : Environment.signatureDomain evs
  rngFresh : Environment.rngFresh evs

end LeanChat.Trust
