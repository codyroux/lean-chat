import LeanChat.Model.ClosureLemmas
import LeanChat.Protocol.Core

/-!
# The symbolic instance of the protocol (`docs/PLAN.md` §6.2, Stage 25)

`Symbolic : Protocol.Scheme` interprets the operations `Protocol.Core` is written against as
Dolev–Yao terms (the right column of the table in `Protocol.Scheme`). The trace semantics
(`Model.Trace`) runs **the same** `Core.compose` and `Core.receive` as the client, at this instance.

* Keys, public and secret, are agents (`A`'s key pairs are `pubEK A`/`priEK A` and `pubSK A`/`priSK A`),
  and a fingerprint is the agent: fingerprints identify keys (the assumption `keyBinding` makes this
  true of the real ones).
* An envelope is the nested pair
  `⦃agent from, ⦃agent to, ⦃nonce id, ⦃number seq, ⦃number time, text body⦄⦄⦄⦄⦄` (`Sym.encodeEnv`);
  the message id is a nonce, the sequence number and the time are public numbers, the body a text.
* Signing for chat gives `sign A ⦃tag chat, p⦄` (`Sym.chatSig`); `content` reads `p` whatever the tag,
  `verify` checks the signer, `checkTag` the tag.
* Sealing to `B` with randomness `k` gives `⦃crypt (pubEK B) (key (sess k)), crypt (sess k) s⦄`
  (`Sym.sealed`): the session key encrypted to `B`, and the signed message under the session key.
  Unsealing needs both parts to match: the first encrypted to us, the second under the key it carries.

Proved:
* `Sym.correct`: the scheme is `Correct` for every pair of agents, so `Core.receive_compose` applies.
* `Sym.compose_eq`: what `Core.compose` produces, as a term.
* `Sym.receive_eq_ok`: what `Core.receive` accepts, as terms: exactly a message sealed to us whose
  signed content is a chat signature by the sender the envelope names, the envelope addressed to us,
  from a pinned contact, with the sequence number expected from it. The security proofs start from
  this. `Sym.authenticate_eq_ok`: the same for checks 1–5.
-/

namespace LeanChat.Model

open Protocol

namespace Sym

/-- The envelopes of the symbolic instance: agents for fingerprints; numbers for the id (a nonce),
    the time and the body (a text). -/
abbrev Env := Envelope Agent Nat Nat Nat

/-- An envelope as a term. -/
def encodeEnv (e : Env) : Msg :=
  ⦃.agent e.fromFpr, ⦃.agent e.toFpr, ⦃.nonce e.msgId, ⦃.number e.seq, ⦃.number e.timestamp, .text e.body⦄⦄⦄⦄⦄

def decodeEnv : Msg → Except String Env
  | ⦃.agent a, ⦃.agent b, ⦃.nonce n, ⦃.number q, ⦃.number time, .text t⦄⦄⦄⦄⦄ => .ok ⟨a, b, n, q, time, t⟩
  | _ => .error "not an envelope"

/-- `a`'s chat signature on `p`. -/
def chatSig (a : Agent) (p : Msg) : Msg := .sign a ⦃.tag .chat, p⦄

/-- `s` sealed to `b` with session key `sess k`. -/
def sealed (b : Agent) (k : Nat) (s : Msg) : Msg :=
  ⦃.crypt (.pubEK b) (.key (.sess k)), .crypt (.sess k) s⦄

def content : Msg → Except String Msg
  | .sign _ ⦃_, p⦄ => .ok p
  | _ => .error "not a signed message"

def verify (c : Agent) : Msg → Except String Unit
  | .sign a _ => if a = c then .ok () else .error "signed with another key"
  | _ => .error "not a signed message"

def checkTag : Msg → Except String Unit
  | .sign _ ⦃.tag .chat, _⦄ => .ok ()
  | _ => .error "not signed for lean-chat"

def unsealMsg (b : Agent) : Msg → Except String Msg
  | ⦃.crypt (.pubEK b') (.key (.sess k)), .crypt (.sess k') s⦄ =>
    if b' = b then (if k' = k then .ok s else .error "integrity check failed")
    else .error "not encrypted to us"
  | _ => .error "not a sealed message"

end Sym

/-- The symbolic instance of `Protocol.Scheme`. -/
abbrev Symbolic : Scheme where
  Wire := Msg
  PubKey := Agent
  SecKey := Agent
  Fpr := Agent
  MsgId := Nat
  Time := Nat
  Body := Nat
  Rand := Nat
  Payload := Msg
  Signed := Msg
  pubOf a := a
  fingerprint a := a
  encode e := .ok (Sym.encodeEnv e)
  decode := Sym.decodeEnv
  sign a _ p := .ok (Sym.chatSig a p)
  content := Sym.content
  verify := Sym.verify
  checkTag := Sym.checkTag
  sealFor b k s := .ok (Sym.sealed b k s)
  unsealWith := Sym.unsealMsg

namespace Sym

/-! ## The operations, inverted -/

@[simp] theorem decodeEnv_encodeEnv (e : Env) : decodeEnv (encodeEnv e) = .ok e := rfl

theorem encodeEnv_injective {e e' : Env} (h : encodeEnv e = encodeEnv e') : e = e' := by
  have d := decodeEnv_encodeEnv e
  rw [h, decodeEnv_encodeEnv] at d
  exact (Except.ok.inj d).symm

theorem decodeEnv_eq_ok {x : Msg} {e : Env} : decodeEnv x = .ok e ↔ x = encodeEnv e := by
  constructor
  · intro h
    unfold decodeEnv at h
    split at h
    · cases h; rfl
    · cases h
  · rintro rfl; rfl

theorem content_eq_ok {s p : Msg} : content s = .ok p ↔ ∃ a t, s = .sign a ⦃t, p⦄ := by
  constructor
  · intro h
    unfold content at h
    split at h
    · cases h; exact ⟨_, _, rfl⟩
    · cases h
  · rintro ⟨a, t, rfl⟩; rfl

theorem verify_eq_ok {c : Agent} {s : Msg} : verify c s = .ok () ↔ ∃ x, s = .sign c x := by
  constructor
  · intro h
    unfold verify at h
    split at h
    · split at h
      · subst_vars; exact ⟨_, rfl⟩
      · cases h
    · cases h
  · rintro ⟨x, rfl⟩; simp [verify]

theorem checkTag_eq_ok {s : Msg} : checkTag s = .ok () ↔ ∃ a p, s = .sign a ⦃.tag .chat, p⦄ := by
  constructor
  · intro h
    unfold checkTag at h
    split at h
    · exact ⟨_, _, rfl⟩
    · cases h
  · rintro ⟨a, p, rfl⟩; rfl

theorem unseal_eq_ok {b : Agent} {w s : Msg} : unsealMsg b w = .ok s ↔ ∃ k, w = sealed b k s := by
  constructor
  · intro h
    unfold unsealMsg at h
    split at h
    · split at h
      · split at h
        · cases h; subst_vars; exact ⟨_, rfl⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨k, rfl⟩; simp [unsealMsg, sealed]

/-! ## The scheme -/

/-- The symbolic scheme is correct for every pair of agents: honest runs work. -/
theorem correct (a b : Agent) : Symbolic.Correct a b where
  decode_encode _ _ h := by cases h; rfl
  content_sign _ _ _ h := by cases h; rfl
  verify_sign _ _ _ h := by cases h; simp [verify, chatSig]
  checkTag_sign _ _ _ h := by cases h; rfl
  unseal_seal _ _ _ h := by cases h; simp [Symbolic, unsealMsg, sealed]

theorem envelope_eq (a b : Agent) (n q time t : Nat) :
    Core.envelope Symbolic a b n q time t = (⟨a, b, n, q, time, t⟩ : Env) := rfl

/-- What `a` sends to `b`, with id `n`, sequence number `q`, time `time`, session key `sess k` and
    body `text t`. -/
theorem compose_eq (a b : Agent) (n q time k t : Nat) :
    Core.compose Symbolic a b n q time k t =
      .ok (sealed b k (chatSig a (encodeEnv ⟨a, b, n, q, time, t⟩))) := rfl

/-- **What checks 1–5 accept, symbolically**: a message sealed to `b` whose content is the chat
    signature, by the sender `e` names, on `e`; `e` is addressed to `b`; the sender is pinned. -/
theorem authenticate_eq_ok {b : Agent} {contacts : Agent → Option Agent} {X : Msg} {e : Env} :
    Core.authenticate Symbolic b contacts X = .ok e ↔
      (∃ k, X = sealed b k (chatSig e.fromFpr (encodeEnv e))) ∧ e.toFpr = b ∧
        contacts e.fromFpr = some e.fromFpr := by
  rw [Core.authenticate_eq_ok]
  constructor
  · rintro ⟨s, c, hs, hd, hc, hv, ht, h4, h5⟩
    change unsealMsg b X = .ok s at hs
    change (content s >>= decodeEnv) = .ok e at hd
    change verify c s = .ok () at hv
    change checkTag s = .ok () at ht
    change c = e.fromFpr at h4
    change e.toFpr = b at h5
    subst h4
    obtain ⟨k, rfl⟩ := unseal_eq_ok.mp hs
    obtain ⟨x, rfl⟩ := verify_eq_ok.mp hv
    obtain ⟨a, p, he⟩ := checkTag_eq_ok.mp ht
    cases he
    have hd : decodeEnv p = .ok e := hd
    rw [decodeEnv_eq_ok] at hd
    subst hd
    exact ⟨⟨k, rfl⟩, h5, hc⟩
  · rintro ⟨⟨k, rfl⟩, h5, hc⟩
    exact ⟨chatSig e.fromFpr (encodeEnv e), e.fromFpr, by simp [Symbolic, unsealMsg, sealed], rfl, hc,
      by simp [verify, chatSig], rfl, rfl, h5⟩

/-- **What `Core.receive` accepts, symbolically.** `b` accepts `e` from `X` exactly when `X` is a
    message sealed to `b` whose content is the chat signature, by the sender `e` names, on `e`;
    `e` is addressed to `b`; the sender is pinned (under its own key); its signed time is within
    `b`'s window; and its sequence number is the one `b` expects from it. -/
theorem receive_eq_ok {b : Agent} {contacts : Agent → Option Agent} {clock : Nat → Timeliness}
    {next : Agent → Nat} {X : Msg} {e : Env} :
    Core.receive Symbolic b contacts clock next X = .ok e ↔
      (∃ k, X = sealed b k (chatSig e.fromFpr (encodeEnv e))) ∧ e.toFpr = b ∧
        contacts e.fromFpr = some e.fromFpr ∧ clock e.timestamp = .timely ∧ e.seq = next e.fromFpr := by
  rw [Core.receive_eq_ok_iff_authenticate, authenticate_eq_ok]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩; exact ⟨h1, h2, h3, h4, h5⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨⟨h1, h2, h3⟩, h4, h5⟩

end Sym

end LeanChat.Model
