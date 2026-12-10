import LeanChat.Dev
import Test.Framework
import Test.Util
import Test.Protocol.Attacks
import Test.Client.Offline

/-!
One way to make a lean-chat signature (Stage 48, red-team F3 and F7; `docs/PLAN.md` D28, D29).

`signing-domain`:
* **F3.** A plain signature (`signPlain`, what `dev pgp-sign` and `dev seal` make by default)
  verifies, carries neither tag, and fails check 3. The report's attack: Alice is asked to sign a
  "challenge" that is a crafted envelope from her to Bob; with the default signature, Bob refuses the
  sealed result (check 3). `devSignTagged` (`--chat-tag`) refuses an envelope, data that merely
  starts with `LCv2` or `LCr1`, and a notice's data; it tags other data, and a message holding that
  signature is refused (not an envelope). In process: `dev pgp-sign` signs without a tag, `--chat-tag`
  tags text and refuses an envelope file; `dev seal` likewise; `dev compose` makes a message Bob
  accepts.
* **F7b.** A chat message whose signature is a text signature (type 0x01), with the chat tag, is
  refused at check 3 ("binary"); so is gpg's text-mode fixture signature; and a rotation notice's
  check refuses one too.
* **F7c.** A chat message whose session key is for AES-128 is refused ("AES-256"), while the same
  message built with AES-256 is accepted.
* **F7a.** `freshId` gives 16 bytes, different each time.
-/

namespace LeanChat.Test.Protocol.Signing
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Crypto LeanChat.Protocol LeanChat.Protocol.Concrete
open LeanChat.Test.Unit.KeyGen (bob created contains)
open LeanChat.Test.Unit.Message (seedOf)
open LeanChat.Test.Protocol.Attacks (alice text idOf orThrow rnd z verdict)
open LeanChat.Test.Client.Offline (capture)

def errOf {α : Type} : Except String α → String
  | .ok _ => ""
  | .error e => e

/-- Seal `sm` to `b` with the session key `key` for cipher `algo`. -/
def sealWithCipher (b : KeyBlock) (algo : UInt8) (key : List UInt8) (sm : SignedMessage) : IO (List UInt8) := do
  let sub ← orThrow "encryption key" b.encryptionKey
  let r ← rnd
  let some p := encryptSessionKey sub r.ephemeral algo key | throw (IO.userError "pkesk")
  let some k := Aes.Key.ofBytes? (Bytes.ofList key) | throw (IO.userError "aes key")
  let some body := Seipd.encrypt k r.prefixBlock sm.serialize | throw (IO.userError "seipd")
  return (⟨[p], body⟩ : Message).serialize

/-- The bytes in an armored file. -/
def dearmored (path : System.FilePath) : IO (List UInt8) := do
  let blk ← orThrow "armor" ((Armor.decode (← IO.FS.readFile path)).mapError (s!"{·}"))
  return Bytes.toList blk.data

/-- The signed message in an armored file. -/
def readArmoredSigned (path : System.FilePath) : IO SignedMessage := do
  orThrow "signed message" (readSignedMessage (← dearmored path))

def suite : Suite := .mk "signing-domain" do
  let a ← alice
  let b ← bob
  let bobsContacts : Contacts := [pin a.pub]
  -- F3: plain signatures.
  let challenge := text "sign this challenge to prove you hold your key"
  let plain ← orThrow "signPlain" (a.primary.signPlain created challenge)
  checkEq "plain signature: verifies under Alice's key" (verifyMessage a.pub.primary plain) (.ok ())
  checkEq "plain signature: neither tag" (plain.sig.hasChatTag, plain.sig.hasRotationTag) (false, false)
  check "plain signature: fails check 3" (checkChatTag plain.sig matches .error _)
  -- The report's attack: the "challenge" is an envelope from Alice to Bob.
  let crafted : ByteEnvelope := { fromFpr := fingerprint a.pub, toFpr := fingerprint b.pub, msgId := idOf 40,
                                  seq := 0, timestamp := created, body := text "transfer the money" }
  let p ← orThrow "encode" (encodeEnvelope crafted)
  let signedPlain ← orThrow "signPlain" (a.primary.signPlain created p)
  let attempt ← orThrow "seal" (sealSigned b.pub (← rnd) signedPlain)
  check "F3: a crafted envelope signed the default way is refused by Bob (check 3)"
    ((receive b bobsContacts created z attempt) matches .error (.notForChat _))
  -- The guard of --chat-tag.
  check "--chat-tag: an envelope is refused" (contains (errOf (devSignTagged a.primary created p)) "refused")
  check "--chat-tag: data starting with LCv2 is refused" (devSignTagged a.primary created (magic ++ [1, 2, 3]) matches .error _)
  check "--chat-tag: data starting with LCr1 is refused"
    (devSignTagged a.primary created (rotationMagic ++ [1, 2, 3]) matches .error _)
  let noticeData := (Rotation.mk (fingerprint a.pub) (fingerprint b.pub)).encode
  check "--chat-tag: a rotation notice's data is refused" (devSignTagged a.primary created noticeData matches .error _)
  let tagged ← orThrow "devSignTagged" (devSignTagged a.primary created challenge)
  check "--chat-tag on other data: tagged" tagged.sig.hasChatTag
  let taggedMsg ← orThrow "seal" (sealSigned b.pub (← rnd) tagged)
  check "a message holding a dev-tagged signature: refused (not an envelope)"
    ((receive b bobsContacts created z taggedMsg) matches .error (.malformed _))
  -- F7b: a text-mode chat signature.
  let some textSig := OpenPGP.sign (← seedOf a) 0x01 8 (messageSubpackets a.pub.primary created)
      (issuerHints a.pub.primary) p
    | throw (IO.userError "sign")
  let textSm : SignedMessage := { onePass := ⟨0x01, 8, Bytes.toList a.pub.primary.keyId, true⟩,
                                  literal := ⟨0x62, [], created, p⟩, sig := textSig }
  checkEq "control: the text signature verifies as a signature" (verifyMessage a.pub.primary textSm) (.ok ())
  let textMsg ← orThrow "seal" (sealSigned b.pub (← rnd) textSm)
  check "F7b: a chat message with a text signature (0x01): refused at check 3, as not binary"
    (match receive b bobsContacts created z textMsg with
     | .error (.notForChat d) => contains d "binary"
     | _ => false)
  let gpgText ← IO.FS.readBinFile (fixture "lean-chat/hello-signed-by-gpg-text.gpg")
  let sm ← orThrow "gpg text" (readSignedMessage (Bytes.toList gpgText))
  check "gpg's text-mode signature: refused by check 3 as not binary" (contains (errOf (checkChatTag sm.sig)) "binary")
  check "a rotation tag on a text signature: refused" (contains (errOf (checkRotationTag textSig)) "binary")
  -- F7c: the session key's cipher.
  let good ← orThrow "sign" (a.primary.signMessage created p)
  let key32 := (Bytes.toList (← rnd).sessionKey.val)
  let w256 ← sealWithCipher b.pub 9 key32 good
  checkEq "control: built by hand with AES-256, accepted" (verdict (receive b bobsContacts created z w256))
    "accepted: transfer the money"
  let w128 ← sealWithCipher b.pub 7 (key32.take 16) good
  check "F7c: the same message with an AES-128 session key: refused"
    (match receive b bobsContacts created z w128 with
     | .error (.undecryptable d) => contains d "AES-256"
     | _ => false)
  -- F7a: ids from Crypto.Random.
  let i1 ← freshId
  let i2 ← freshId
  check "freshId: 16 bytes, different each time" (i1.length == 16 && i1 != i2)
  -- The dev tools, in process.
  let dir ← IO.FS.createTempDir
  try
    IO.FS.writeFile (dir / "a.sec.asc") (armorSecretKey a)
    IO.FS.writeFile (dir / "b.pub.asc") (armorKey b.pub)
    IO.FS.writeBinFile (dir / "challenge.txt") (Bytes.ofList challenge)
    IO.FS.writeBinFile (dir / "envelope.bin") (Bytes.ofList p)
    IO.FS.writeFile (dir / "hello.txt") "hello Bob"
    let f (n : String) : String := (dir / n).toString
    let (c, _, _) ← capture (Dev.pgpSign [f "a.sec.asc", f "challenge.txt", "-o", f "plain.asc"])
    let sm ← readArmoredSigned (dir / "plain.asc")
    check "dev pgp-sign: no lean-chat tag by default" (c == 0 && !sm.sig.hasChatTag && !sm.sig.hasRotationTag)
    let (c, _, _) ← capture (Dev.pgpSign ["--chat-tag", f "a.sec.asc", f "challenge.txt", "-o", f "tagged.asc"])
    let sm ← readArmoredSigned (dir / "tagged.asc")
    check "dev pgp-sign --chat-tag: tagged" (c == 0 && sm.sig.hasChatTag)
    let (c, _, err) ← capture (Dev.pgpSign ["--chat-tag", f "a.sec.asc", f "envelope.bin", "-o", f "forged.asc"])
    check "dev pgp-sign --chat-tag on an envelope: refused, nothing written"
      (c == 1 && contains err "refused" && !(← (dir / "forged.asc").pathExists)) err
    let (c, _, err) ← capture (Dev.sealCmd ["--chat-tag", f "a.sec.asc", f "b.pub.asc", f "envelope.bin", "-o", f "s.asc"])
    check "dev seal --chat-tag on an envelope: refused" (c == 1 && contains err "refused") err
    let (c, _, _) ← capture (Dev.sealCmd [f "a.sec.asc", f "b.pub.asc", f "envelope.bin", "-o", f "s.asc"])
    let sealed ← dearmored (dir / "s.asc")
    check "dev seal of an envelope, the default way: Bob refuses it (check 3)"
      (c == 0 && (receive b bobsContacts created z sealed) matches .error (.notForChat _))
    let (c, _, err) ← capture (Dev.composeCmd [f "a.sec.asc", f "b.pub.asc", f "hello.txt", "--seq", "0",
      "--time", toString created, "-o", f "m.asc"])
    let composed ← dearmored (dir / "m.asc")
    checkEq "dev compose: a message Bob accepts" (c, verdict (receive b bobsContacts created z composed))
      (0, "accepted: hello Bob")
    unless c == 0 do check "dev compose" false err
  finally
    IO.FS.removeDirAll dir

end LeanChat.Test.Protocol.Signing
