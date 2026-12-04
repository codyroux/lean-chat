import LeanChat.Protocol.Envelope

/-!
# The protocol's interface to cryptography (`docs/PLAN.md` §2)

`Protocol.Core` is written once, against this interface, and instantiated twice:
* `Protocol.Concrete`: bytes and OpenPGP. This is what the executables run.
* `Model.Symbolic` (Stage 25): Dolev–Yao terms. This is what the security theorems are about.

A chat message is an envelope, encoded, signed with the chat tag, then sealed to the recipient:

```
seal (recipient key) (sign (sender key) (encode envelope))
```

The operations follow the layers of that message, so each check of `Core.receive` is one call:

| operation    | concrete (OpenPGP)                               | symbolic (Stage 25)              |
|--------------|--------------------------------------------------|----------------------------------|
| `encode`     | the envelope codec, refusing invalid envelopes   | nested pairs                     |
| `sign`       | signed message, chat tag in the hashed area      | `sign A ⦃tag chat, x⦄`           |
| `content`    | the literal data (not yet verified)              | `x` of `sign A ⦃t, x⦄`           |
| `verify`     | one-pass packet and signature, under a key       | the signer is the key's agent    |
| `checkTag`   | the chat tag is in the hashed area               | `t = tag chat`                   |
| `sealFor`    | PKESK to the encryption subkey, SEIPDv1 with MDC | `⦃crypt (pubEK B) K, crypt K s⦄` |
| `unsealWith` | parse strictly, decrypt, check the MDC           | match and decrypt with `priEK B` |

Everything is pure: randomness (`Rand`, the message id) comes in as arguments.

`Scheme.Correct` lists what an honest run needs: what is sealed unseals, what is signed verifies and
carries the tag, what is encoded decodes. `Core.receive_compose` shows that it suffices for the
recipient to accept the sender's message, and `Concrete.correct` that OpenPGP provides it (under the
primitive contracts).
-/

namespace LeanChat.Protocol

/-- The operations `Protocol.Core` needs. Errors are explanations for the user, nothing more: the
    core only distinguishes success from failure. -/
structure Scheme where
  /-- A message as it travels. -/
  Wire : Type
  /-- A user's public key: what a contact pins. -/
  PubKey : Type
  /-- A user's own secret key. -/
  SecKey : Type
  /-- A fingerprint, naming a key in envelopes. -/
  Fpr : Type
  /-- A message id. -/
  MsgId : Type
  Time : Type
  /-- A message's text. -/
  Body : Type
  /-- The randomness sealing uses (concretely: ephemeral key, session key, prefix). -/
  Rand : Type
  /-- An encoded envelope: the data that is signed. -/
  Payload : Type
  /-- A signed payload. -/
  Signed : Type
  [fprEq : DecidableEq Fpr]
  pubOf : SecKey → PubKey
  fingerprint : PubKey → Fpr
  encode : Envelope Fpr MsgId Time Body → Except String Payload
  decode : Payload → Except String (Envelope Fpr MsgId Time Body)
  /-- Sign for chat (with the chat tag), at a time. -/
  sign : SecKey → Time → Payload → Except String Signed
  /-- The signed payload, without checking anything. -/
  content : Signed → Except String Payload
  /-- Check 2: the signature verifies under the key. -/
  verify : PubKey → Signed → Except String Unit
  /-- Check 3: the signature was made for chat. -/
  checkTag : Signed → Except String Unit
  sealFor : PubKey → Rand → Signed → Except String Wire
  /-- Check 1: decrypt with our key, with integrity. -/
  unsealWith : SecKey → Wire → Except String Signed

attribute [instance] Scheme.fprEq

namespace Scheme

variable (S : Scheme)

/-- An envelope of the scheme. -/
abbrev Env := Envelope S.Fpr S.MsgId S.Time S.Body

/-- What an honest run from `sender` to `recipient` needs of the scheme. -/
structure Correct (sender recipient : S.SecKey) : Prop where
  decode_encode : ∀ e p, S.encode e = .ok p → S.decode p = .ok e
  content_sign : ∀ t p s, S.sign sender t p = .ok s → S.content s = .ok p
  verify_sign : ∀ t p s, S.sign sender t p = .ok s → S.verify (S.pubOf sender) s = .ok ()
  checkTag_sign : ∀ t p s, S.sign sender t p = .ok s → S.checkTag s = .ok ()
  unseal_seal : ∀ r s w, S.sealFor (S.pubOf recipient) r s = .ok w → S.unsealWith recipient w = .ok s

end Scheme

end LeanChat.Protocol
