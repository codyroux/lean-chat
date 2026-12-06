import LeanChat.Protocol.Scheme

/-!
# The protocol core: compose and receive (`docs/PLAN.md` §2.2, §10.1)

Written once, generic over `Scheme`. The client runs it with `Protocol.Concrete`; the security proof
(Stages 25–29) runs **this same code** with the symbolic scheme.

`compose` builds the envelope (our fingerprint, the recipient's, the id, the sequence number, the
time, the text), encodes it, signs it with the chat tag, and seals it to the recipient.

`receive` accepts a message only if all seven checks hold, in this order, and says which failed:

1. it unseals with our secret key (integrity check included);
   then its content must decode as an envelope, and `fromFpr` must name one of our contacts;
2. the signature verifies under that contact's pinned key;
3. the signature carries the chat tag in its hashed area (no cross-context replay);
4. `fromFpr` is the fingerprint of the key that verified the signature;
5. `toFpr` is our fingerprint (no surreptitious forwarding);
7. the signed time is within the receiver's window (D13, Stage 36): not more than `maxAge` before
   its clock (`stale`, perhaps withheld by the server) nor more than `maxSkew` after it;
6. `seq` is the next sequence number we expect from `fromFpr` (D9): below it, the message is a
   `replay`; above it, it is `early` (an earlier message is missing).

Checks 1–5 are `authenticate`, check 7 is `onTime`, check 6 is `inOrder`, and `receive` is the three
in turn: a client that gets `early` uses `authenticate` to learn the sender and the number, and holds
the message; a message refused for its time is never held. Contacts, the clock and the counters come
in as functions, so the client can back them with files and its clock (`window now`), and the model
with the trace (Stage 25).

Proved:
* `receive_eq_ok`: `receive` accepts exactly when all the checks hold. The security proofs start
  from this.
* `receive_compose`: if the scheme is `Correct` for the two keys, the recipient accepts what the sender
  composed, provided it has the sender pinned and expects that sequence number: honest runs work.
* `receive_in_order`, `receive_on_time`, `receive_addressed_to_us`, `receive_signed_by_contact`:
  what acceptance implies, one check at a time; `receive_eq_early`: what `early` means;
  `window_eq_timely`: what the window is.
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
  /-- Check 6: a sequence number already used: received before. -/
  | replay
  /-- Check 6: the sequence number is ahead of the one expected: an earlier message is missing. -/
  | early (expected got : Nat)
  /-- Check 7: signed too long before the receiver's clock. -/
  | stale
  /-- Check 7: signed after the receiver's clock (beyond the allowed skew). -/
  | fromTheFuture
  deriving Repr, DecidableEq, Inhabited

/-- Where a signed time falls in the receiver's window (check 7). -/
inductive Timeliness where
  | timely
  | stale
  | future
  deriving Repr, DecidableEq, Inhabited

/-- The check of §2.2 a rejection comes from (decoding and the contact lookup are part of check 2). -/
def Rejection.check : Rejection → Nat
  | .undecryptable _ => 1
  | .malformed _ | .unknownSender | .badSignature _ => 2
  | .notForChat _ => 3
  | .senderMismatch => 4
  | .notForUs => 5
  | .replay | .early .. => 6
  | .stale | .fromTheFuture => 7

/-- Sequence numbers are shown counting from 1. -/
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
    | .early e g => s!"out of order: this is message {g + 1} from the sender, but message {e + 1} has not arrived"
    | .stale => "signed more than 30 days ago: too old to accept (the server may have held it back)"
    | .fromTheFuture => "signed at a time ahead of this computer's clock: check the clocks"

namespace Core

variable (S : Scheme)

/-- The envelope `me` sends to `to`. -/
def envelope (me : S.SecKey) (to : S.PubKey) (id : S.MsgId) (seq : Nat) (time : S.Time)
    (body : S.Body) : S.Env :=
  ⟨S.fingerprint (S.pubOf me), S.fingerprint to, id, seq, time, body⟩

/-- Compose a message from `me` to `to`: encode the envelope, sign it for chat, seal it. -/
def compose (me : S.SecKey) (to : S.PubKey) (id : S.MsgId) (seq : Nat) (time : S.Time) (rnd : S.Rand)
    (body : S.Body) : Except String S.Wire := do
  let p ← S.encode (envelope S me to id seq time body)
  let s ← S.sign me time p
  S.sealFor to rnd s

/-- Checks 1–5: the message is for us, from a contact, signed by it for chat. -/
def authenticate (me : S.SecKey) (contacts : S.Fpr → Option S.PubKey) (w : S.Wire) :
    Except Rejection S.Env :=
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
            else .ok e

/-- Check 6: the sequence number is the one expected from the sender. -/
def inOrder (next : S.Fpr → Nat) (e : S.Env) : Except Rejection S.Env :=
  if e.seq < next e.fromFpr then .error .replay
  else if e.seq = next e.fromFpr then .ok e
  else .error (.early (next e.fromFpr) e.seq)

/-- Check 7: the signed time is within the receiver's window (`clock`, from its own clock). -/
def onTime (clock : S.Time → Timeliness) (e : S.Env) : Except Rejection S.Env :=
  match clock e.timestamp with
  | .timely => .ok e
  | .stale => .error .stale
  | .future => .error .fromTheFuture

/-- Receive a message: accept it only if checks 1–7 hold, else say which failed. Checks 1–5, then 7,
    then 6: a message refused for its time is never held. -/
def receive (me : S.SecKey) (contacts : S.Fpr → Option S.PubKey) (clock : S.Time → Timeliness)
    (next : S.Fpr → Nat) (w : S.Wire) : Except Rejection S.Env :=
  match authenticate S me contacts w with
  | .error r => .error r
  | .ok e =>
    match onTime S clock e with
    | .error r => .error r
    | .ok e => inOrder S next e

/-! ## Proofs -/

variable {S}

/-- What checks 1–5 accept. -/
theorem authenticate_eq_ok {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey} {w : S.Wire}
    {e : S.Env} :
    authenticate S me contacts w = .ok e ↔
      ∃ s c, S.unsealWith me w = .ok s ∧ (S.content s >>= S.decode) = .ok e ∧
        contacts e.fromFpr = some c ∧ S.verify c s = .ok () ∧ S.checkTag s = .ok () ∧
        S.fingerprint c = e.fromFpr ∧ e.toFpr = S.fingerprint (S.pubOf me) := by
  constructor
  · intro h
    unfold authenticate at h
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
                · rename_i h4 h5
                  cases h
                  exact ⟨s, c, hs, he, hc, hv, ht, Classical.not_not.mp h4, Classical.not_not.mp h5⟩
  · rintro ⟨s, c, hs, he, hc, hv, ht, h4, h5⟩
    simp [authenticate, hs, he, hc, hv, ht, h4, h5]

theorem inOrder_eq_ok {next : S.Fpr → Nat} {e e' : S.Env} :
    inOrder S next e = .ok e' ↔ e' = e ∧ e.seq = next e.fromFpr := by
  unfold inOrder
  by_cases h1 : e.seq < next e.fromFpr
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff, not_and]
    omega
  · by_cases h2 : e.seq = next e.fromFpr
    · simp [h2, eq_comm]
    · simp [h1, h2]

theorem onTime_eq_ok {clock : S.Time → Timeliness} {e e' : S.Env} :
    onTime S clock e = .ok e' ↔ e' = e ∧ clock e.timestamp = .timely := by
  unfold onTime
  cases h : clock e.timestamp <;> simp [eq_comm]

/-- `receive` is checks 1–5, then 7, then 6. -/
theorem receive_eq_ok_iff_authenticate {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {clock : S.Time → Timeliness} {next : S.Fpr → Nat} {w : S.Wire} {e : S.Env} :
    receive S me contacts clock next w = .ok e ↔
      authenticate S me contacts w = .ok e ∧ clock e.timestamp = .timely ∧ e.seq = next e.fromFpr := by
  unfold receive
  constructor
  · intro h
    split at h
    · cases h
    · rename_i e₁ ha
      split at h
      · cases h
      · rename_i e₂ ht
        obtain ⟨rfl, h6⟩ := inOrder_eq_ok.mp h
        obtain ⟨rfl, h7⟩ := onTime_eq_ok.mp ht
        exact ⟨ha, h7, h6⟩
  · rintro ⟨ha, h7, h6⟩
    have ht : onTime S clock e = .ok e := onTime_eq_ok.mpr ⟨rfl, h7⟩
    simp only [ha, ht]
    exact inOrder_eq_ok.mpr ⟨rfl, h6⟩

/-- **What acceptance means.** `receive` accepts `e` exactly when the message unseals with our key to a
    signed payload decoding to `e`, from a contact whose pinned key verifies the signature, has the
    fingerprint `e` names, and whose signature carries the chat tag; and `e` is addressed to us,
    signed at a time within our window, with the sequence number we expect from that sender. -/
theorem receive_eq_ok {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {clock : S.Time → Timeliness} {next : S.Fpr → Nat} {w : S.Wire} {e : S.Env} :
    receive S me contacts clock next w = .ok e ↔
      ∃ s c, S.unsealWith me w = .ok s ∧ (S.content s >>= S.decode) = .ok e ∧
        contacts e.fromFpr = some c ∧ S.verify c s = .ok () ∧ S.checkTag s = .ok () ∧
        S.fingerprint c = e.fromFpr ∧ e.toFpr = S.fingerprint (S.pubOf me) ∧
        clock e.timestamp = .timely ∧ e.seq = next e.fromFpr := by
  rw [receive_eq_ok_iff_authenticate, authenticate_eq_ok]
  constructor
  · rintro ⟨⟨s, c, h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩; exact ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · rintro ⟨s, c, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨⟨s, c, h1, h2, h3, h4, h5, h6, h7⟩, h8, h9⟩

/-- Checks 1–5 never answer `early`. -/
theorem authenticate_ne_early {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey} {w : S.Wire}
    {n m : Nat} : authenticate S me contacts w ≠ .error (.early n m) := by
  unfold authenticate
  repeat' split
  all_goals simp

/-- **What `early` means**: the message passes checks 1–5 and 7, and its sequence number is ahead of
    the one expected from its sender, which the rejection reports. -/
theorem receive_eq_early {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {clock : S.Time → Timeliness} {next : S.Fpr → Nat} {w : S.Wire} {n m : Nat} :
    receive S me contacts clock next w = .error (.early n m) ↔
      ∃ e, authenticate S me contacts w = .ok e ∧ clock e.timestamp = .timely ∧ n = next e.fromFpr ∧
        m = e.seq ∧ n < m := by
  unfold receive
  split
  · rename_i r hr
    constructor
    · intro h
      cases h
      exact absurd hr authenticate_ne_early
    · rintro ⟨e, he, -⟩; rw [he] at hr; cases hr
  · rename_i e he
    split
    · rename_i r hr
      constructor
      · intro h
        cases h
        unfold onTime at hr
        split at hr <;> cases hr
      · rintro ⟨e', he', ht, -⟩
        rw [he] at he'
        injection he' with h
        subst h
        rw [(onTime_eq_ok (S := S) (clock := clock) (e := e) (e' := e)).mpr ⟨rfl, ht⟩] at hr
        cases hr
    · rename_i e₂ ht
      obtain ⟨rfl, h7⟩ := onTime_eq_ok.mp ht
      unfold inOrder
      constructor
      · intro h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i h1 h2
            cases h
            exact ⟨e₂, he, h7, rfl, rfl, by omega⟩
      · rintro ⟨e', he', -, rfl, rfl, hlt⟩
        rw [he] at he'
        cases he'
        simp only [Nat.not_lt.mpr (Nat.le_of_lt hlt), ↓reduceIte, Nat.ne_of_gt hlt]

/-- An accepted message has the sequence number expected from its sender (check 6). -/
theorem receive_in_order {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {clock : S.Time → Timeliness} {next : S.Fpr → Nat} {w : S.Wire} {e : S.Env}
    (h : receive S me contacts clock next w = .ok e) : e.seq = next e.fromFpr :=
  (receive_eq_ok_iff_authenticate.mp h).2.2

/-- An accepted message was signed at a time within the receiver's window (check 7). -/
theorem receive_on_time {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {clock : S.Time → Timeliness} {next : S.Fpr → Nat} {w : S.Wire} {e : S.Env}
    (h : receive S me contacts clock next w = .ok e) : clock e.timestamp = .timely :=
  (receive_eq_ok_iff_authenticate.mp h).2.1

/-- An accepted message is addressed to us (check 5). -/
theorem receive_addressed_to_us {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {clock : S.Time → Timeliness} {next : S.Fpr → Nat} {w : S.Wire} {e : S.Env}
    (h : receive S me contacts clock next w = .ok e) : e.toFpr = S.fingerprint (S.pubOf me) := by
  obtain ⟨_, _, _, _, _, _, _, _, h5, _⟩ := receive_eq_ok.mp h
  exact h5

/-- An accepted message was signed for chat, under the key pinned for the sender it names, whose
    fingerprint is that sender's (checks 2–4). -/
theorem receive_signed_by_contact {me : S.SecKey} {contacts : S.Fpr → Option S.PubKey}
    {clock : S.Time → Timeliness} {next : S.Fpr → Nat} {w : S.Wire} {e : S.Env}
    (h : receive S me contacts clock next w = .ok e) :
    ∃ s c, S.unsealWith me w = .ok s ∧ contacts e.fromFpr = some c ∧ S.fingerprint c = e.fromFpr ∧
      S.verify c s = .ok () ∧ S.checkTag s = .ok () := by
  obtain ⟨s, c, hs, _, hc, hv, ht, h4, _, _⟩ := receive_eq_ok.mp h
  exact ⟨s, c, hs, hc, h4, hv, ht⟩

/-- **Honest runs work.** If the scheme is correct for the two keys, the recipient accepts what the
    sender composed, given that it has the sender's key pinned under its fingerprint, finds the
    signed time within its window, and expects that sequence number from it. -/
theorem receive_compose {a b : S.SecKey} (hc : S.Correct a b) {id : S.MsgId} {seq : Nat}
    {time : S.Time} {rnd : S.Rand} {body : S.Body} {w : S.Wire}
    (hw : compose S a (S.pubOf b) id seq time rnd body = .ok w)
    {contacts : S.Fpr → Option S.PubKey} (hcon : contacts (S.fingerprint (S.pubOf a)) = some (S.pubOf a))
    {clock : S.Time → Timeliness} (hclock : clock time = .timely)
    {next : S.Fpr → Nat} (hnext : next (S.fingerprint (S.pubOf a)) = seq) :
    receive S b contacts clock next w = .ok (envelope S a (S.pubOf b) id seq time body) := by
  unfold compose at hw
  cases hp : S.encode (envelope S a (S.pubOf b) id seq time body) with
  | error => simp [hp, bind, Except.bind] at hw
  | ok p =>
    cases hs : S.sign a time p with
    | error => simp [hp, hs, bind, Except.bind] at hw
    | ok s =>
      simp only [hp, hs, bind, Except.bind] at hw
      refine receive_eq_ok.mpr ⟨s, S.pubOf a, hc.unseal_seal _ _ _ hw, ?_, hcon, hc.verify_sign _ _ _ hs,
        hc.checkTag_sign _ _ _ hs, rfl, rfl, hclock, hnext.symm⟩
      simp [hc.content_sign _ _ _ hs, hc.decode_encode _ _ hp, bind, Except.bind]

end Core

/-! ## The window -/

/-- A message signed more than this many seconds before the receiver's clock is refused (30 days). -/
def maxAge : Nat := 30 * 86400

/-- A message signed more than this many seconds after the receiver's clock is refused (5 minutes). -/
def maxSkew : Nat := 300

/-- The receiver's window at its clock reading `now`, for schemes with times in seconds. -/
def window (now : Nat) (t : Nat) : Timeliness :=
  if t + maxAge < now then .stale
  else if now + maxSkew < t then .future
  else .timely

theorem window_eq_timely {now t : Nat} : window now t = .timely ↔ now ≤ t + maxAge ∧ t ≤ now + maxSkew := by
  unfold window
  by_cases h1 : t + maxAge < now
  · simp only [h1, ↓reduceIte, reduceCtorEq, false_iff, not_and]; omega
  · by_cases h2 : now + maxSkew < t
    · simp only [h1, h2, ↓reduceIte, reduceCtorEq, false_iff, not_and]; omega
    · simp only [h1, h2, ↓reduceIte, true_iff]; omega

end LeanChat.Protocol
