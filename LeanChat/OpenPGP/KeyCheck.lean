import LeanChat.OpenPGP.EncryptedMessage
import LeanChat.OpenPGP.Revocation
import LeanChat.Util.Time

/-!
# Whether a public key may be used for chat, at a given time

What lean-chat requires of a key before pinning it as a contact (`contact add`), before sealing to
it, and of its own key:

* the primary key is an Ed25519 signing key (profile D1);
* the key is not revoked: a revocation that verifies is named as such, with its date and reason
  (Stage 41);
* **every** signature in the key is a good self-signature. Revocations, third-party certifications,
  direct-key signatures and broken signatures are all refused (fail-closed: lean-chat does not
  interpret them);
* every user ID has a self-signature; the newest one has not expired, does not say the key has expired,
  and, if it has key flags, allows signing;
* the encryption subkey (`KeyBlock.encryptionKey`) has a binding signature whose newest one has not
  expired and does not say the subkey has expired.

Expiration times are relative: a signature expires `sigExpiration` seconds after its creation, a key
`keyExpiration` seconds after the key's creation (RFC 9580 §5.2.3.18, §5.2.3.13); `0` means never.
-/

namespace LeanChat.OpenPGP

/-- Whether something created at `created`, with lifetime `lifetime` (`0`: unlimited), has expired at
    `now`. -/
def expiredAt (created lifetime now : Nat) : Bool := lifetime ≠ 0 && created + lifetime ≤ now

/-- The newest good signature among `sigs`, given their reports. -/
def newestGood (reports : List SigReport) (sigs : List Packet) : Option Signature :=
  let good := (reports.zip sigs).filterMap fun (r, p) =>
    if r.result matches .ok () then (parseSignature p.body).toOption else none
  good.foldl (init := none) fun best s =>
    match best with
    | some b => if s.creationTime?.getD 0 ≥ b.creationTime?.getD 0 then some s else some b
    | none => some s

/-- Check a self-signature's own expiration, and the expiration it gives the key `k`. -/
def checkSelfSigTimes (what : String) (k : PublicKey) (sig : Signature) (now : Nat) :
    Except String Unit := do
  let created := sig.creationTime?.getD 0
  let sigLife := sig.sigExpiration?.getD 0
  if expiredAt created sigLife now then
    throw s!"the self-signature on {what} expired on {Time.utcDate (created + sigLife)}"
  let keyLife := sig.keyExpiration?.getD 0
  if expiredAt k.created keyLife now then
    throw s!"{what} expired on {Time.utcDate (k.created + keyLife)}"

/-- Check a key for use in chat at time `now`; returns its encryption subkey. -/
def checkKey (b : KeyBlock) (now : Nat) : Except String PublicKey := do
  unless b.primary.material matches .ed25519 _ do
    throw "the primary key is not an Ed25519 signing key (lean-chat's profile)"
  if let some rev := b.revocations.head? then
    throw s!"the key was revoked on {Time.utcDate (rev.creationTime?.getD 0)} ({rev.revocationText})"
  for r in selfSignatureReports b do
    if let .error e := r.result then throw s!"{r.target}: {e}"
  for (uid, sigs) in b.userIds do
    let name := s!"user ID \"{(String.fromUTF8? (Bytes.ofList uid)).getD "?"}\""
    let reports := sigs.map (checkKeySig b.primary name [0x10, 0x11, 0x12, 0x13] (userIdHashInput b.primary uid))
    let some sig := newestGood reports sigs | throw s!"{name} has no self-signature"
    checkSelfSigTimes s!"the key (according to {name})" b.primary sig now
    if let some flags := sig.keyFlags? then
      if flags &&& Subpacket.flagSign = 0 then throw s!"the primary key is not allowed to sign (according to {name})"
  let sub ← b.encryptionKey
  let sigs := ((b.subkeys.find? (·.1 == sub)).map (·.2)).getD []
  let some binding := newestGood (subkeyReports b sub sigs) sigs
    | throw "the encryption subkey has no binding signature"
  checkSelfSigTimes s!"the encryption subkey {upperHex sub.keyId}" sub binding now
  return sub

end LeanChat.OpenPGP
