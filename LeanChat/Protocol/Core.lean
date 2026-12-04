import LeanChat.Protocol.Scheme

/-!
# The protocol core: compose and receive (`docs/PLAN.md` §2.2)

Written once, generic over `Scheme`. The client runs it with `Protocol.Concrete`; the security proof
(Stages 25–29) runs **this same code** with the symbolic scheme.

`compose` builds the envelope (our fingerprint, the recipient's, the id, the time, the text), encodes
it, signs it with the chat tag, and seals it to the recipient.

`receive` accepts a message only if all six checks of §2.2 hold, in this order, and says which failed:

1. it unseals with our secret key (integrity check included);
   then its content must decode as an envelope, and `fromFpr` must name one of our contacts;
2. the signature verifies under that contact's pinned key;
3. the signature carries the chat tag in its hashed area (no cross-context replay);
4. `fromFpr` is the fingerprint of the key that verified the signature;
5. `toFpr` is our fingerprint (no surreptitious forwarding);
6. `(fromFpr, msgId)` is not in the seen-set (no replay).

Contacts and the seen-set come in as functions, so the client can back them with files (Stage 15) and
the model with the trace (Stage 25).

Proved:
* `receive_eq_ok`: `receive` accepts exactly when all the checks hold. The security proofs start
  from this.
* `receive_compose`: if the scheme is `Correct` for the two keys, the recipient accepts what the sender
  composed, provided it has the sender pinned and has not seen the id: honest runs work.
* `receive_not_seen`, `receive_addressed_to_us`, `receive_signed_by_contact`: what acceptance implies, one
  check at a time.
-/

namespace LeanChat.Protocol

/-- Why a message was refused. -/
inductive Rejection where
  /-- Check 1: not encrypted to us, or not intact. -/
  | undecryptable (detail : String)
  /-- What is inside is not a signed chat envelope. -/
  | malformed (detail : String)
  /-- The envelope names a sender we have not pinned. -/
  | unknownSender
  /-- Check 2: the signature does not verify under the pinned key. -/
  | badSignature (detail : String)
  /-- Check 3: the signature was not made for lean-chat. -/
  | notForChat (detail : String)
  /-- Check 4: the pinned key does not have the fingerprint the envelope names. -/
  | senderMismatch
  /-- Check 5: the envelope is addressed to someone else. -/
  | notForUs
  /-- Check 6: already received. -/
  | replay
  deriving Repr, DecidableEq, Inhabited

/-- The check of §2.2 a rejection comes from (decoding and the contact lookup are part of check 2). -/
def Rejection.check : Rejection → Nat
  | .undecryptable _ => 1
  | .malformed _ | .unknownSender | .badSignature _ => 2
  | .notForChat _ => 3
  | .senderMismatch => 4
  | .notForUs => 5
  | .replay => 6

instance : ToString Rejection where
  toString
    | .undecryptable d => s!"cannot decrypt: {d}"
    | .malformed d => s!"not a lean-chat message: {d}"
    | .unknownSender => "the sender is not one of your contacts"
    | .badSignature d => s!"the signature is not the sender's: {d}"
    | .notForChat d => s!"not signed for lean-chat: {d}"
    | .senderMismatch => "the key pinned for the sender does not have the fingerprint the message names"
    | .notForUs => "the message is addressed to someone else; it may have been forwarded"
    | .replay => "this message was already received (replay)"

namespace Core

variable (S : Scheme)

/-- The envelope `me` sends to `to`. -/
def envelope (me : S.SecKey) (to : S.PubKey) (id : S.MsgId) (time : S.Time) (body : S.Body) : S.Env :=
  ⟨S.fingerprint (S.pubOf me), S.fingerprint to, id, time, body⟩

/-- Compose a message from `me` to `to`: encode the envelope, sign it for chat, seal it. -/
def compose (me : S.SecKey) (to : S.PubKey) (id : S.MsgId) (time : S.Time) (rnd : S.Rand)
    (body : S.Body) : Except String S.Wire := do
  let p ← S.encode (envelope S me to id time body)
  let s ← S.sign me time p
  S.sealFor to rnd s

/-- Receive a message: accept it only if checks 1–6 hold, else say which failed. -/
def receive (me : S.SecKey) (contacts : S.Fpr → Option S.PubKey) (seen : S.Fpr → S.MsgId → Bool)
    (w : S.Wire) : Except Rejection S.Env :=
  match S.unsealWith me w with
  | .error d => .error (.undecryptable d)
  | .ok s =>
    match S.content s >>= S.decode with
    | .error d => .error (.malformed d)
    | .ok e =>
      match contacts e.fromFpr with
      | none => .error .unknownSender
      | some c =>
        match S.verify c s with
        | .error d => .error (.badSignature d)
        | .ok () =>
          match S.checkTag s with
          | .error d => .error (.notForChat d)
          | .ok () =>
            if S.fingerprint c ≠ e.fromFpr then .error .senderMismatch
            else if e.toFpr ≠ S.fingerprint (S.pubOf me) then .error .notForUs
            else if seen e.fromFpr e.msgId then .error .replay
            else .ok e

/-! ## Proofs -/

variable {S}

/-- **What acceptance means.** `receive` accepts `e` exactly when the message unseals with our key to a
    signed payload decoding to `e`, from a contact whose pinned key verifies the signature, has the
    fingerprint `e` names, and whose signature carries the chat tag; and `e` is addressed to us, with an
    id not seen before from that sender. -/
theorem receive_eq_ok {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {seen : S.Fpr → S.MsgId → Bool} {w : S.Wire} {e : S.Env} :
    receive S me contacts seen w = .ok e ↔
      ∃ s c, S.unsealWith me w = .ok s ∧ (S.content s >>= S.decode) = .ok e ∧
        contacts e.fromFpr = some c ∧ S.verify c s = .ok () ∧ S.checkTag s = .ok () ∧
        S.fingerprint c = e.fromFpr ∧ e.toFpr = S.fingerprint (S.pubOf me) ∧
        seen e.fromFpr e.msgId = false := by
  constructor
  · intro h
    unfold receive at h
    split at h
    · cases h
    · rename_i s hs
      split at h
      · cases h
      · rename_i e' he
        split at h
        · cases h
        · rename_i c hc
          split at h
          · cases h
          · rename_i hv
            split at h
            · cases h
            · rename_i ht
              split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · cases h
                  · rename_i h4 h5 h6
                    cases h
                    exact ⟨s, c, hs, he, hc, hv, ht, Classical.not_not.mp h4, Classical.not_not.mp h5,
                      by simpa using h6⟩
  · rintro ⟨s, c, hs, he, hc, hv, ht, h4, h5, h6⟩
    simp [receive, hs, he, hc, hv, ht, h4, h5, h6]

/-- An accepted message was not seen before (check 6). -/
theorem receive_not_seen {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {seen : S.Fpr → S.MsgId → Bool} {w : S.Wire} {e : S.Env}
    (h : receive S me contacts seen w = .ok e) : seen e.fromFpr e.msgId = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h6⟩ := receive_eq_ok.mp h
  exact h6

/-- An accepted message is addressed to us (check 5). -/
theorem receive_addressed_to_us {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {seen : S.Fpr → S.MsgId → Bool} {w : S.Wire} {e : S.Env}
    (h : receive S me contacts seen w = .ok e) : e.toFpr = S.fingerprint (S.pubOf me) := by
  obtain ⟨_, _, _, _, _, _, _, _, h5, _⟩ := receive_eq_ok.mp h
  exact h5

/-- An accepted message was signed for chat, under the key pinned for the sender it names, whose
    fingerprint is that sender's (checks 2–4). -/
theorem receive_signed_by_contact {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {seen : S.Fpr → S.MsgId → Bool} {w : S.Wire} {e : S.Env}
    (h : receive S me contacts seen w = .ok e) :
    ∃ s c, S.unsealWith me w = .ok s ∧ contacts e.fromFpr = some c ∧ S.fingerprint c = e.fromFpr ∧
      S.verify c s = .ok () ∧ S.checkTag s = .ok () := by
  obtain ⟨s, c, hs, _, hc, hv, ht, h4, _, _⟩ := receive_eq_ok.mp h
  exact ⟨s, c, hs, hc, h4, hv, ht⟩

/-- **Honest runs work.** If the scheme is correct for the two keys, the recipient accepts what the
    sender composed, given that it has the sender's key pinned under its fingerprint and has not seen
    the id from it. -/
theorem receive_compose {a b : S.SecKey} (hc : S.Correct a b) {id : S.MsgId} {time : S.Time}
    {rnd : S.Rand} {body : S.Body} {w : S.Wire}
    (hw : compose S a (S.pubOf b) id time rnd body = .ok w)
    {contacts : S.Fpr → Option S.PubKey} (hcon : contacts (S.fingerprint (S.pubOf a)) = some (S.pubOf a))
    {seen : S.Fpr → S.MsgId → Bool} (hseen : seen (S.fingerprint (S.pubOf a)) id = false) :
    receive S b contacts seen w = .ok (envelope S a (S.pubOf b) id time body) := by
  unfold compose at hw
  cases hp : S.encode (envelope S a (S.pubOf b) id time body) with
  | error => simp [hp, bind, Except.bind] at hw
  | ok p =>
    cases hs : S.sign a time p with
    | error => simp [hp, hs, bind, Except.bind] at hw
    | ok s =>
      simp only [hp, hs, bind, Except.bind] at hw
      refine receive_eq_ok.mpr ⟨s, S.pubOf a, hc.unseal_seal _ _ _ hw, ?_, hcon, hc.verify_sign _ _ _ hs,
        hc.checkTag_sign _ _ _ hs, rfl, rfl, hseen⟩
      simp [hc.content_sign _ _ _ hs, hc.decode_encode _ _ hp, bind, Except.bind]

end Core

end LeanChat.Protocol
