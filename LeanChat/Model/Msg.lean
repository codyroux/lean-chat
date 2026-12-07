import LeanChat.Model.Set

/-!
# Symbolic messages (`docs/PLAN.md` §6.1, Stage 23)

The Dolev–Yao terms the security proof is about, in the style of Paulson's inductive method. A term
is built from atoms by pairing, encryption and signing; cryptography is perfect: a ciphertext reveals
nothing without the key that opens it, and a signature cannot be made without the signer's key.

* **Agents.** `user n` are the users; `spy` is the attacker, who also runs the server (D3). Which
  users are compromised is a parameter of the later theorems (`bad`), not part of the terms.
* **Keys.** Each agent has an encryption key pair (the Curve25519 subkey: `pubEK`, `priEK`) and a
  signing key pair (the Ed25519 primary key: `pubSK`, `priSK`); `sess n` are the symmetric session
  keys, fresh for each message. `invKey` gives the key that undoes a key: the private half for a
  public key and back, a session key for itself.
* **Atoms.** `agent`, `key`, and `tag` (the signing context: `chat` is the lean-chat notation of
  §2.2, `other n` any other use of a signing key) are public: the attacker can build any of them;
  so is `number n` (a time). `nonce n` (message ids) and `text n` (message bodies) are unguessable:
  the attacker has them only by learning them, or by inventing fresh ones (the trace rule `gen`,
  `Model.Trace`). A body is an unguessable value so that confidentiality can be stated as "the
  attacker never has it" (`text t ∉ analz (spies evs)`).
* **Constructors.** `mpair x y` (written `⦃x, y⦄`); `crypt k x`, encryption under `k` (a PKESK when
  `k = pubEK b`, the SEIPD packet when `k = sess n`); `sign a x`, `a`'s signature on `x`, which also
  reveals `x` (OpenPGP signatures do not hide what they sign). A chat signature is
  `sign a ⦃tag chat, envelope⦄`: the notation is part of the signed data.

Proved: `invKey_invKey`, `invKey_injective`.
-/

namespace LeanChat.Model

/-- The participants: users, and the attacker. -/
inductive Agent where
  | user (n : Nat)
  | spy
  deriving DecidableEq, Inhabited

inductive Key where
  /-- `a`'s public encryption key (the Curve25519 subkey). -/
  | pubEK (a : Agent)
  | priEK (a : Agent)
  /-- `a`'s public signing key (the Ed25519 primary key). -/
  | pubSK (a : Agent)
  | priSK (a : Agent)
  /-- A symmetric session key. -/
  | sess (n : Nat)
  deriving DecidableEq, Inhabited

/-- The key that undoes `k`. -/
def invKey : Key → Key
  | .pubEK a => .priEK a
  | .priEK a => .pubEK a
  | .pubSK a => .priSK a
  | .priSK a => .pubSK a
  | .sess n => .sess n

@[simp] theorem invKey_invKey (k : Key) : invKey (invKey k) = k := by
  cases k <;> rfl

theorem invKey_injective {k k' : Key} (h : invKey k = invKey k') : k = k' := by
  rw [← invKey_invKey k, h, invKey_invKey]

@[simp] theorem invKey_eq_iff {k k' : Key} : invKey k = invKey k' ↔ k = k' :=
  ⟨invKey_injective, congrArg invKey⟩

@[simp] theorem invKey_sess (n : Nat) : invKey (.sess n) = .sess n := rfl
@[simp] theorem invKey_pubEK (a : Agent) : invKey (.pubEK a) = .priEK a := rfl
@[simp] theorem invKey_priEK (a : Agent) : invKey (.priEK a) = .pubEK a := rfl
@[simp] theorem invKey_pubSK (a : Agent) : invKey (.pubSK a) = .priSK a := rfl
@[simp] theorem invKey_priSK (a : Agent) : invKey (.priSK a) = .pubSK a := rfl

/-- The context a signature is made for. -/
inductive Tag where
  /-- The lean-chat notation (`protocol@lean-chat=v1`, §2.2). -/
  | chat
  /-- Any other use of a signing key (gpg documents, other applications, …). -/
  | other (n : Nat)
  /-- A rotation notice: the key names its successor (`rotation@lean-chat=v1`, Stage 43). -/
  | rotate
  deriving DecidableEq, Inhabited

inductive Msg where
  | agent (a : Agent)
  | nonce (n : Nat)
  | text (n : Nat)
  | number (n : Nat)
  | key (k : Key)
  | tag (t : Tag)
  | mpair (x y : Msg)
  | crypt (k : Key) (x : Msg)
  | sign (a : Agent) (x : Msg)
  deriving DecidableEq, Inhabited

/-- `⦃x, y⦄`: the pair of `x` and `y`. -/
notation "⦃" x ", " y "⦄" => Msg.mpair x y

namespace Msg

/-- An atom: not a pair, a ciphertext or a signature. -/
def Atomic : Msg → Prop
  | mpair .. | crypt .. | sign .. => False
  | _ => True

@[simp] theorem atomic_agent (a : Agent) : Atomic (agent a) := trivial
@[simp] theorem atomic_nonce (n : Nat) : Atomic (nonce n) := trivial
@[simp] theorem atomic_text (n : Nat) : Atomic (text n) := trivial
@[simp] theorem atomic_number (n : Nat) : Atomic (number n) := trivial
@[simp] theorem atomic_key (k : Key) : Atomic (key k) := trivial
@[simp] theorem atomic_tag (t : Tag) : Atomic (tag t) := trivial

end Msg

/-! ## Printing, in the notation of the papers (`user 1`, `⦃x, y⦄`, `crypt (sess 1) x`) -/

def Agent.toString : Agent → String
  | .user n => s!"user {n}"
  | .spy => "spy"

/-- In parentheses, unless it is a single word or a pair. -/
private def paren (s : String) : String :=
  if s.any (· == ' ') && !s.startsWith "⦃" then s!"({s})" else s

def Key.toString : Key → String
  | .pubEK a => s!"pubEK {paren a.toString}"
  | .priEK a => s!"priEK {paren a.toString}"
  | .pubSK a => s!"pubSK {paren a.toString}"
  | .priSK a => s!"priSK {paren a.toString}"
  | .sess n => s!"sess {n}"

def Tag.toString : Tag → String
  | .chat => "chat"
  | .other n => s!"other {n}"
  | .rotate => "rotate"

def Msg.toString : Msg → String
  | .agent a => s!"agent {paren a.toString}"
  | .nonce n => s!"nonce {n}"
  | .text n => s!"text {n}"
  | .number n => s!"number {n}"
  | .key k => s!"key {paren k.toString}"
  | .tag t => s!"tag {paren t.toString}"
  | .mpair x y => s!"⦃{x.toString}, {y.toString}⦄"
  | .crypt k x => s!"crypt {paren k.toString} {paren x.toString}"
  | .sign a x => s!"sign {paren a.toString} {paren x.toString}"

instance : ToString Agent := ⟨Agent.toString⟩
instance : ToString Key := ⟨Key.toString⟩
instance : ToString Tag := ⟨Tag.toString⟩
instance : ToString Msg := ⟨Msg.toString⟩
instance : Repr Agent := ⟨fun a _ => a.toString⟩
instance : Repr Key := ⟨fun k _ => k.toString⟩
instance : Repr Tag := ⟨fun t _ => t.toString⟩
instance : Repr Msg := ⟨fun x _ => x.toString⟩

end LeanChat.Model
