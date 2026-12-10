import LeanChat.Protocol.Rotation

/-!
# Tagged signatures for developers (`docs/PLAN.md` D28, Stage 48, red-team F3)

`lean-chat dev pgp-sign` and `dev seal` sign any file. By default they sign without a lean-chat tag
(`SecretKey.signPlain`), as `gpg --sign` does, so what they make is never a chat message or a
rotation notice (`signPlainMessage_no_tags`). With `--chat-tag`, kept so that the test fixtures stay
reproducible, they call `devSignTagged`, which refuses data that looks like lean-chat's own: data
starting with an envelope's magic (`LCv2`) or a notice's (`LCr1`), or that decodes as either. A
dev-tagged signature is therefore over data that is not an envelope, and no client accepts a
message holding it (`devSignTagged_not_received`).

Within lean-chat, only the protocol (`Concrete.scheme`, used by `compose`) and this module may sign
with the chat tag, and only `rotateTo` with the rotation tag: `trust-report` checks it (reference
rules, `Audit.References`). Signing envelope bytes by hand with gpg and the lean-chat notation is
still outside what lean-chat can prevent (`Environment.signatureDomain`).

Proved:
* `devSignTagged_not_protocol`: what `devSignTagged` signs decodes neither as an envelope nor as a
  notice, and starts with neither magic;
* `devSignTagged_not_received`: a message whose signed content is a dev-tagged signature is refused
  by `receive`, for every receiver, contacts, clock and counters.
-/

namespace LeanChat.Protocol

open LeanChat.OpenPGP

/-- Data lean-chat itself signs with a tag: it starts like an envelope or a rotation notice, or
    decodes as one. -/
def protocolLike (data : List UInt8) : Bool :=
  magic.isPrefixOf data || rotationMagic.isPrefixOf data ||
    (Concrete.decodeEnvelope data).toBool || (Rotation.decode data).toBool

/-- Sign `data` with the chat tag, for developers (`--chat-tag`): refused for data that looks like
    lean-chat's own (`protocolLike`). -/
def devSignTagged (k : SecretKey) (created : Nat) (data : List UInt8) : Except String SignedMessage :=
  if protocolLike data then
    .error "refused: the data looks like a lean-chat envelope or rotation notice; lean-chat tags those only when it composes a message (lean-chat send) or rotates (lean-chat rotate)"
  else k.signMessage created data

theorem SecretKey.signMessage_literal {k : SecretKey} {created : Nat} {data : List UInt8}
    {sm : SignedMessage} (h : k.signMessage created data = .ok sm) : sm.literal.data = data := by
  unfold SecretKey.signMessage at h
  split at h
  · split at h
    · rename_i hs; cases h; rw [OpenPGP.signMessage_literal hs]
    · cases h
  · cases h
  · cases h

/-- **What a developer tags is not lean-chat's**: neither magic, and it decodes neither as an
    envelope nor as a rotation notice. -/
theorem devSignTagged_not_protocol {k : SecretKey} {created : Nat} {data : List UInt8} {sm : SignedMessage}
    (h : devSignTagged k created data = .ok sm) :
    sm.literal.data = data ∧ magic.isPrefixOf data = false ∧ rotationMagic.isPrefixOf data = false ∧
      (∀ e, Concrete.decodeEnvelope data ≠ .ok e) ∧ (∀ r, Rotation.decode data ≠ .ok r) := by
  unfold devSignTagged at h
  split at h
  · cases h
  · rename_i hp
    have hp' : protocolLike data = false := by simpa using hp
    simp only [protocolLike, Bool.or_eq_false_iff] at hp'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hp'
    refine ⟨SecretKey.signMessage_literal h, h1, h2, fun e he => ?_, fun r hr => ?_⟩
    · simp [he, Except.toBool] at h3
    · simp [hr, Except.toBool] at h4

/-- **A dev-tagged signature is never a chat message**: whatever receiver opens a message whose
    signed content is one, `receive` refuses it (the content is not an envelope). -/
theorem devSignTagged_not_received {k : SecretKey} {created : Nat} {data : List UInt8}
    {sm : SignedMessage} (h : devSignTagged k created data = .ok sm) {me : SecretKeyBlock}
    {w : List UInt8} (hu : Concrete.unsealBytes me w = .ok sm) (cs : Concrete.Contacts) (now : Nat)
    (next : List UInt8 → Nat) (e : ByteEnvelope) : Concrete.receive me cs now next w ≠ .ok e := by
  intro hr
  obtain ⟨s, c, hs, hd, -⟩ := (Core.receive_eq_ok (S := Concrete.scheme)).mp hr
  have hs' : Concrete.unsealBytes me w = .ok s := hs
  rw [hu] at hs'
  cases hs'
  obtain ⟨hlit, -, -, hne, -⟩ := devSignTagged_not_protocol h
  have hd' : Concrete.decodeEnvelope sm.literal.data = .ok e := hd
  rw [hlit] at hd'
  exact hne e hd'

end LeanChat.Protocol
