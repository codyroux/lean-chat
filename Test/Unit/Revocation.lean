import LeanChat.OpenPGP.KeyCheck
import LeanChat.Protocol.Rotation
import Test.Protocol.Attacks

/-!
Revocations and rotation notices (Stage 41, `OpenPGP.Revocation`, `Protocol.Rotation`).

`revocation`:
* Bob's key revokes itself: the revocation verifies, with its reason; tampered, under another key,
  or of another type, it does not. The certificate reads back, armored and binary.
* Bob's key with the revocation added: `KeyBlock.revocations` finds it and `checkKey` names it; a
  revocation by another key in Bob's key block is not one.
* gpg's certificates (`scripts/gen-revocation-fixtures.sh`): Dana's revoked key as gpg exports it
  (`checkKey` says revoked, for compromise, with gpg's description); the revocation alone (binary);
  the certificate gpg wrote ahead for its own key Greg (text, and a `:` before `BEGIN`), which
  verifies under Greg's key and not under Dana's; Greg's key itself is usable.

`rotation`:
* Alice's notice naming Carol's key as her successor verifies, with Alice's and Carol's
  fingerprints; checked against another new key, under another old key, or tampered, it does not.
* The notice's data: strict decoding (wrong magic, wrong length).
* Domain separation: a notice fails check 3 (no chat tag), a chat message fails the rotation check,
  and a signature with both tags is not a notice.
-/

namespace LeanChat.Test.Unit.Revocation
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol
open LeanChat.Test.Protocol.Attacks (alice carol mallory orThrow)
open LeanChat.Test.Unit.KeyGen (bob created)
open LeanChat.Test.Unit.Message (dana seedOf)

def okText {α : Type} : Except String α → String
  | .ok _ => "ok"
  | .error e => s!"error: {e}"

def isOk {α : Type} (r : Except String α) : Bool := r matches .ok _

/-- Flip a bit of the signature value. -/
def tamper (sig : Signature) : Signature := { sig with s := sig.s.set 3 (sig.s.getD 3 0 ^^^ 0x01) }

def readFile (rel : String) : IO ByteArray := IO.FS.readBinFile (fixture rel)

def revocationSuite : Suite := .mk "revocation" do
  let b ← bob
  let a ← alice
  let later := created + 86400
  let sig ← orThrow "revoke" (b.revoke later RevocationReason.superseded
    (Bytes.toList (Bytes.ofString "moved to a new key")))
  checkEq "Bob's revocation verifies under Bob's key" (okText (verifyRevocation b.pub.primary sig)) "ok"
  checkEq "its reason reads back" (sig.revocationText) "the key was superseded: moved to a new key"
  check "superseded is not a revocation for compromise" (!sig.revokedForCompromise)
  let sig2 ← orThrow "revoke" (b.revoke later RevocationReason.compromised [])
  check "compromised is" sig2.revokedForCompromise
  check "tampered: does not verify" (!isOk (verifyRevocation b.pub.primary (tamper sig)))
  IO.println s!"    tampered: {okText (verifyRevocation b.pub.primary (tamper sig))}"
  check "under Alice's key: does not verify" (!isOk (verifyRevocation a.pub.primary sig))
  let chat ← orThrow "sign" (b.primary.signMessage later [1, 2, 3])
  IO.println s!"    a chat signature as a revocation: {okText (verifyRevocation b.pub.primary chat.sig)}"
  check "a chat signature is not a revocation" (!isOk (verifyRevocation b.pub.primary chat.sig))
  -- Certificates.
  checkEq "the armored certificate reads back"
    ((readRevocation (armorRevocation sig).toUTF8).toOption.map (·.serialize)) (some sig.serialize)
  checkEq "the binary certificate reads back"
    ((readRevocation (Bytes.ofList (serializeAll (revocationPackets sig)))).toOption.map (·.serialize))
    (some sig.serialize)
  check "a certificate of two packets is refused"
    (!isOk (readRevocationBytes (serializeAll (revocationPackets sig ++ revocationPackets sig))))
  -- In a key block.
  let revoked := b.pub.addRevocation sig
  checkEq "KeyBlock.revocations finds it" revoked.revocations.length 1
  IO.println s!"    checkKey of Bob's revoked key: {okText (checkKey revoked later)}"
  check "checkKey names the revocation"
    ((okText (checkKey revoked later)).startsWith "error: the key was revoked on")
  let alienSig ← orThrow "revoke" (a.revoke later RevocationReason.compromised [])
  checkEq "Alice's revocation in Bob's key block revokes nothing"
    (b.pub.addRevocation alienSig).revocations.length 0
  check "Bob's key without revocations is usable" (isOk (checkKey b.pub later))
  -- gpg.
  let d ← dana
  let danaRevoked ← orThrow "read" (readKeyBlock (← readFile "revocation/dana-revoked.pub.asc"))
  checkEq "gpg's export of Dana's revoked key: one revocation" danaRevoked.revocations.length 1
  IO.println s!"    checkKey of Dana's key revoked by gpg: {okText (checkKey danaRevoked later)}"
  check "checkKey: revoked, for compromise, with gpg's description"
    ((okText (checkKey danaRevoked later)).endsWith
      "(the key was compromised: Test revocation of Dana)")
  let danaRev ← orThrow "read" (readRevocation (← readFile "revocation/dana.rev.gpg"))
  checkEq "gpg's revocation alone (binary) verifies under Dana's key"
    (okText (verifyRevocation d.pub.primary danaRev)) "ok"
  check "and is for compromise" danaRev.revokedForCompromise
  let greg ← orThrow "read" (readKeyBlock (← readFile "revocation/greg.pub.asc"))
  let gregRev ← orThrow "read" (readRevocation (← readFile "revocation/greg.rev"))
  checkEq "the certificate gpg wrote ahead for Greg (text, ':BEGIN') verifies under Greg's key"
    (okText (verifyRevocation greg.primary gregRev)) "ok"
  checkEq "its reason: none given" gregRev.revocationText "no reason specified"
  check "no reason counts as compromise" gregRev.revokedForCompromise
  check "Greg's certificate does not revoke Dana's key" (!isOk (verifyRevocation d.pub.primary gregRev))
  check "Greg's key itself is usable" (isOk (checkKey greg later))

def rotationSuite : Suite := .mk "rotation" do
  let a ← alice
  let c ← carol
  let m ← mallory
  let later := created + 86400
  let n ← orThrow "rotate" (a.rotateTo c.pub later)
  checkEq "Alice's notice naming Carol's key verifies"
    ((verifyRotation a.pub c.pub n).toOption)
    (some ⟨Concrete.fingerprint a.pub, Concrete.fingerprint c.pub⟩)
  IO.println s!"    checked against Mallory's key as the successor: {okText (verifyRotation a.pub m.pub n)}"
  check "checked against another successor: refused" (!isOk (verifyRotation a.pub m.pub n))
  check "checked under Mallory's key as the old one: refused" (!isOk (verifyRotation m.pub c.pub n))
  let lit := n.literal
  let forged := { n with literal := { lit with data := (Rotation.encode
    ⟨Concrete.fingerprint a.pub, Concrete.fingerprint m.pub⟩) } }
  IO.println s!"    the data changed to name Mallory: {okText (verifyRotation a.pub m.pub forged)}"
  check "the data changed to name Mallory: refused" (!isOk (verifyRotation a.pub m.pub forged))
  -- The data.
  let r : Rotation := ⟨Concrete.fingerprint a.pub, Concrete.fingerprint c.pub⟩
  checkEq "decode ∘ encode" (Rotation.decode r.encode).toOption (some r)
  check "wrong magic: refused" (!isOk (Rotation.decode ([0x4C, 0x43, 0x76, 0x32] ++ r.oldFpr ++ r.newFpr)))
  check "one byte short: refused" (!isOk (Rotation.decode (r.encode.dropLast)))
  -- Domain separation.
  IO.println s!"    the notice at check 3: {okText (checkChatTag n.sig)}"
  check "a notice fails check 3" (!isOk (checkChatTag n.sig))
  let chat ← orThrow "sign" (a.primary.signMessage later r.encode)
  IO.println s!"    a chat message with a notice's data: {okText (verifyRotation a.pub c.pub chat)}"
  check "a chat message with a notice's data is not a notice" (!isOk (verifyRotation a.pub c.pub chat))
  let some both := OpenPGP.sign (← seedOf a) 0x00 8
      (rotationSubpackets a.pub.primary later ++ [chatTag.subpacket]) (issuerHints a.pub.primary) r.encode
    | throw (IO.userError "sign failed")
  let bothMsg : SignedMessage := { n with sig := both }
  IO.println s!"    a signature with both tags: {okText (verifyRotation a.pub c.pub bothMsg)}"
  check "a signature with both tags is not a notice" (!isOk (verifyRotation a.pub c.pub bothMsg))

end LeanChat.Test.Unit.Revocation
