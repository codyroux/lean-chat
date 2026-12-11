import LeanChat.Protocol.Concrete
import LeanChat.Protocol.Rotation
import Test.Framework
import Test.Util
import Test.Unit.KeyGen
import Test.Unit.SignedMessage
import Test.Unit.Message

/-!
The protocol core over OpenPGP, in process (Stage 14).

* **Honest runs** (`protocol-honest`): Alice and Bob exchange messages; the accepted envelope is exactly
  the one composed. The test keys meet the hypotheses of `Concrete.receive_compose`, so the theorem
  covers these runs too.
* **Attacks** (`protocol-attacks`): each must be rejected, by the check `docs/PLAN.md` §2.2 assigns
  to it, with its reason (printed by `lake test`):
  tampering, a wrong recipient, forwarding (Bob re-encrypts Alice's message to Carol), an unknown
  sender, a key mismatch (Mallory signs as Alice; a contact entry pinning Alice's fingerprint to
  Mallory's key), something signed that is not an envelope, a missing chat tag, a tag only in the
  unhashed area, gpg's signed envelope (no tag), replays (the same message again, re-encrypted, or an
  old number), and messages out of order (a number ahead of the one expected: `early`).
-/

namespace LeanChat.Test.Protocol.Attacks
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Crypto LeanChat.Protocol LeanChat.Protocol.Concrete
open LeanChat.Test.Unit.KeyGen (bob created contains)
open LeanChat.Test.Unit.Message (dana seedOf readFixture)

/-- A reproducible key: seed and scalar are 32 consecutive byte values from `start`. -/
def keyFrom (name : String) (start : Nat) : IO SecretKeyBlock := do
  let bytesFrom (s : Nat) := ByteArray.mk ((List.range 32).map (fun i => UInt8.ofNat (s + i))).toArray
  let params : Option KeyGen.Params := do
    let signSeed ← BytesN.ofBytes? (bytesFrom start)
    let encScalar ← BytesN.ofBytes? (bytesFrom (start + 32))
    return { userId := Bytes.toList (Bytes.ofString s!"{name} Example <{name.toLower}@example.org>"),
             created, signSeed, encScalar }
  match params.bind KeyGen.generate with
  | some b => pure b
  | none => throw (IO.userError s!"generating {name}'s key failed")

def alice : IO SecretKeyBlock := keyFrom "Alice" 0x10
def carol : IO SecretKeyBlock := keyFrom "Carol" 0x90
def mallory : IO SecretKeyBlock := keyFrom "Mallory" 0xb0

def text (s : String) : List UInt8 := Bytes.toList (Bytes.ofString s)

def idOf (n : Nat) : List UInt8 := (List.range 16).map fun i => UInt8.ofNat (n + i)

def orThrow {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def rnd : IO EncryptionRandomness := EncryptionRandomness.generate

/-- Counters expecting number 0 from everyone: a receiver that has delivered nothing yet. -/
def z : List UInt8 → Nat := fun _ => 0

/-- Compose from `a` to `b`, with sequence number `seq`. -/
def send (a : SecretKeyBlock) (b : KeyBlock) (id : List UInt8) (body : String) (seq : Nat := 0) :
    IO (List UInt8) := do
  orThrow "compose" (compose a b id seq created (← rnd) (text body))

def verdict (r : Except Rejection ByteEnvelope) : String :=
  match r with
  | .ok e => s!"accepted: {e.text}"
  | .error rej => toString rej

/-- Expect a rejection by check `n` of the given kind, and print it. -/
def expectRejected (name : String) (r : Except Rejection ByteEnvelope) (n : Nat)
    (kind : Rejection → Bool) (detail : String := "") : TestM Unit := do
  match r with
  | .ok _ => check s!"{name}: rejected" false "accepted"
  | .error rej =>
    IO.println s!"    {name}: rejected by check {rej.check}: {rej}"
    check s!"{name}: rejected by check {n}" (kind rej && rej.check == n) (toString rej)
    unless detail.isEmpty do
      check s!"{name}: the reason mentions \"{detail}\"" (contains (toString rej) detail) (toString rej)

/-- Whether the key meets `Concrete.SenderOk` and `Concrete.RecipientOk` (with its only decryption
    subkey), so `Concrete.receive_compose` applies to it. -/
def meetsTheorem (b : SecretKeyBlock) : Bool :=
  b.primary.consistent && (b.pub.primary.material matches .ed25519 _) &&
    match b.decryptionKeys with
    | [k] => k.consistent && (k.pub.material matches .cv25519 ..) &&
      (match b.pub.encryptionKey with
       | .ok sub => sub == k.pub
       | .error _ => false)
    | _ => false

/-- Whether `n` occurs in `h` as a contiguous run of bytes. -/
def occursIn (n h : List UInt8) : Bool :=
  (List.range (h.length + 1)).any fun i => (h.drop i).take n.length == n

def honestSuite : Suite := .mk "protocol-honest" do
  let a ← alice
  let b ← bob
  for (name, k) in [("Alice", a), ("Bob", b), ("Carol", ← carol), ("Mallory", ← mallory), ("Dana", ← dana)] do
    check s!"{name}'s key meets the hypotheses of Concrete.receive_compose" (meetsTheorem k)
  -- The witness's other hypotheses (`Security.assumptions_satisfiable`, Stage 53), on the test keys:
  -- Alice, Bob, and Carol's key standing for Alice's next one have different fingerprints, and the
  -- notice Alice's key makes naming the next one verifies under it (`verifyRotation_rotateTo`).
  let c ← carol
  let notice ← orThrow "rotateTo" (a.rotateTo c.pub created)
  check "the witness's hypotheses: three different fingerprints, and Alice's notice verifies, naming both keys"
    ([fingerprint a.pub, fingerprint b.pub, fingerprint c.pub].eraseDups.length == 3 &&
      match verifyRotation a.pub c.pub notice with
      | .ok r => r.oldFpr == fingerprint a.pub && r.newFpr == fingerprint c.pub
      | .error _ => false)
  let w ← send a b.pub (idOf 1) "hello Bob"
  let bobsContacts : Contacts := [pin a.pub]
  let r := receive b bobsContacts created z w
  IO.println s!"    Alice to Bob: {verdict r}"
  checkEq "Alice to Bob: accepted, with the envelope composed" r.toOption
    (some { fromFpr := fingerprint a.pub, toFpr := fingerprint b.pub, msgId := idOf 1, seq := 0, timestamp := created,
            body := text "hello Bob" })
  checkEq "the accepted text" (r.toOption.map (·.text)) (some "hello Bob")
  -- The reply, with Bob as sender.
  let w2 ← send b a.pub (idOf 2) "hi Alice ✓"
  checkEq "Bob to Alice: accepted" ((receive a [pin b.pub] created z w2).toOption.map (·.text)) (some "hi Alice ✓")
  -- The message is a profile message gpg can read: it parses strictly, and opens to a tagged signed message.
  match parseMessage w with
  | .ok m =>
    check "the wire message is a lean-chat profile message" (decide m.Valid)
    -- `Concrete.compose_bytes` (Stage 54): one PKESK, for Bob's encryption subkey; the plaintext is
    -- not in the bytes (a check on this message, not a theorem: a ciphertext could contain it by chance).
    check "its bytes (compose_bytes): one PKESK, made for Bob's encryption subkey"
      (match b.pub.encryptionKey with
       | .ok sub => m.pkesks.map (·.keyId) == [Bytes.toList sub.keyId]
       | .error _ => false)
    check "the plaintext does not occur in the bytes" (!occursIn (text "hello Bob") w)
    match openMessage b.decryptionKeys m with
    | .ok sm => check "its signature is Alice's, with the chat tag" (verifyChatMessage a.pub.primary sm matches .ok ())
    | .error err => check "opens" false err
  | .error err => check "parses" false err
  -- Several contacts, an empty message, a long message.
  let many : Contacts := [pin (← carol).pub, pin (← mallory).pub, pin a.pub]
  checkEq "accepted with several contacts" ((receive b many created z w).toOption.map (·.text)) (some "hello Bob")
  let w3 ← send a b.pub (idOf 3) ""
  checkEq "an empty message" ((receive b many created z w3).toOption.map (·.text)) (some "")
  let long := String.ofList (List.replicate 5000 'x')
  let w4 ← send a b.pub (idOf 4) long
  checkEq "a 5000-character message" ((receive b many created z w4).toOption.map (·.text)) (some long)
  -- Composing refuses an invalid envelope.
  check "an id of the wrong length is refused when composing"
    (match compose a b.pub (idOf 1).dropLast 0 created (← rnd) (text "x") with
     | .error err => contains err "16 bytes"
     | .ok _ => false)
  check "a body that is not UTF-8 is refused when composing"
    (match compose a b.pub (idOf 1) 0 created (← rnd) [0xC3, 0x28] with
     | .error err => contains err "UTF-8"
     | .ok _ => false)

/-- Sign `data` as `a` would, but with chosen hashed and unhashed subpackets, and seal it to `b`. -/
def signedWith (a : SecretKeyBlock) (b : KeyBlock) (hashed unhashed : List RawSubpacket) (data : List UInt8) :
    IO (List UInt8) := do
  let some sig := OpenPGP.sign (← seedOf a) 0x00 8 hashed unhashed data
    | throw (IO.userError "sign failed")
  let sm : SignedMessage := { onePass := ⟨0x00, 8, Bytes.toList a.pub.primary.keyId, true⟩,
                              literal := ⟨0x62, [], created, data⟩, sig }
  orThrow "seal" (sealSigned b (← rnd) sm)

def attackSuite : Suite := .mk "protocol-attacks" do
  let a ← alice
  let b ← bob
  let c ← carol
  let m ← mallory
  let d ← dana
  let bobsContacts : Contacts := [pin a.pub, pin m.pub, pin d.pub]
  let w ← send a b.pub (idOf 1) "meet at noon"
  checkEq "control: Alice's message to Bob is accepted" (verdict (receive b bobsContacts created z w))
    "accepted: meet at noon"

  -- Tampering: a changed bit in the session key packet, the encrypted data, or the MDC.
  for (where_, pos) in [("session key packet", 20), ("encrypted data", w.length / 2), ("MDC", w.length - 3)] do
    let w' := w.set pos (w.getD pos 0 ^^^ 0x04)
    expectRejected s!"tampering ({where_})" (receive b bobsContacts created z w') 1 (· matches .undecryptable _)
  expectRejected "truncated" (receive b bobsContacts created z w.dropLast) 1 (· matches .undecryptable _)
  expectRejected "not a message at all" (receive b bobsContacts created z (text "hello")) 1 (· matches .undecryptable _)

  -- Wrong recipient: Carol has Alice as a contact, but the message is for Bob.
  expectRejected "wrong recipient (Carol receives Alice's message to Bob)" (receive c [pin a.pub] created z w) 1
    (· matches .undecryptable _) "not encrypted to this key"

  -- Forwarding: Bob decrypts Alice's message and re-encrypts her signed message to Carol. Checks 1–4
  -- pass (it decrypts for Carol; it is Alice's signature, for chat; it names Alice), check 5 does not.
  let s ← orThrow "Bob opens" (unsealBytes b w)
  let fwd ← orThrow "Bob re-encrypts to Carol" (sealSigned c.pub (← rnd) s)
  expectRejected "forwarded (Bob re-encrypts Alice's message to Carol)" (receive c [pin a.pub] created z fwd) 5
    (· matches .notForUs)

  -- Unknown sender: Carol writes to Bob, who has not pinned her key.
  let fromCarol ← send c b.pub (idOf 7) "hi, it's Carol"
  expectRejected "unknown sender (Carol, not a contact of Bob)" (receive b bobsContacts created z fromCarol) 2
    (· matches .unknownSender)

  -- Key mismatch: Mallory (a contact) signs an envelope that names Alice as its sender.
  let asAlice : ByteEnvelope := { fromFpr := fingerprint a.pub, toFpr := fingerprint b.pub, msgId := idOf 8,
                                  seq := 0, timestamp := created, body := text "send money" }
  let payload ← orThrow "encode" (encodeEnvelope asAlice)
  let sm ← orThrow "Mallory signs" (m.primary.signMessage created payload)
  let forged ← orThrow "seal" (sealSigned b.pub (← rnd) sm)
  expectRejected "key mismatch (Mallory signs an envelope naming Alice)" (receive b bobsContacts created z forged) 2
    (· matches .badSignature _)
  -- And if Bob's contact list wrongly pins Mallory's key under Alice's fingerprint: the signature
  -- verifies under the pinned key, but that key's fingerprint is not the one the envelope names.
  let corrupted : Contacts := [(fingerprint a.pub, m.pub)]
  expectRejected "key mismatch (Mallory's key pinned under Alice's fingerprint)" (receive b corrupted created z forged) 4
    (· matches .senderMismatch)
  checkEq "control: with Mallory's key pinned under Alice's fingerprint, Alice's real message fails check 2"
    ((receive b corrupted created z w) matches .error (.badSignature _)) true

  -- Signed for chat, but not an envelope.
  let notEnvelope ← orThrow "seal" (sealSigned b.pub (← rnd)
    (← orThrow "sign" (a.primary.signMessage created (text "just some text"))))
  expectRejected "signed for chat, but not an envelope" (receive b bobsContacts created z notEnvelope) 2
    (· matches .malformed _) "magic"

  -- Missing chat tag, and a tag only in the unhashed area (made in process).
  let env1 ← orThrow "encode" (encodeEnvelope { asAlice with body := text "hi Bob", msgId := idOf 9 })
  let untaggedHashed := [Subpacket.issuerFingerprint (Bytes.toList a.pub.primary.fingerprint),
    Subpacket.creationTime created]
  expectRejected "no chat tag" (receive b bobsContacts created z (← signedWith a b.pub untaggedHashed [] env1)) 3
    (· matches .notForChat _) "does not carry the lean-chat tag"
  expectRejected "chat tag only in the unhashed area"
    (receive b bobsContacts created z (← signedWith a b.pub untaggedHashed [chatTag.subpacket] env1)) 3
    (· matches .notForChat _) "only in the unhashed area"
  checkEq "control: the same subpackets plus the hashed tag are accepted"
    (verdict (receive b bobsContacts created z (← signedWith a b.pub (untaggedHashed ++ [chatTag.subpacket]) [] env1)))
    "accepted: hi Bob"
  -- gpg's signed and encrypted envelope from Dana to Bob (Stage 13's fixture): no tag.
  let replay ← orThrow "fixture" (← readFixture "lean-chat/replay-untagged.gpg")
  expectRejected "signed by gpg (Dana's valid envelope to Bob, no tag)"
    (receive b bobsContacts created z replay.serialize) 3 (· matches .notForChat _)

  -- Replay in the same session: accept once (number 0), count it, then the same message again.
  let r1 := receive b bobsContacts created z w
  let .ok e := r1 | check "first delivery accepted" false (verdict r1)
  let after : Counters := ({} : Counters).set e.fromFpr (e.seq + 1)
  expectRejected "replay (same session)" (receive b bobsContacts created after.get w) 6 (· matches .replay)
  -- A re-encryption of the same signed message by Alice's client (new session key) is the same message.
  let reenc ← orThrow "re-encrypt" (sealSigned b.pub (← rnd) (← orThrow "open" (unsealBytes b w)))
  check "the re-encrypted copy differs on the wire" (reenc != w)
  expectRejected "replay (same signed message, encrypted again)" (receive b bobsContacts created after.get reenc) 6
    (· matches .replay)
  -- Alice's next number is accepted; Mallory's first message is not affected by Alice's counter.
  let w2 ← send a b.pub (idOf 2) "second" (seq := 1)
  checkEq "Alice's next number is accepted" (verdict (receive b bobsContacts created after.get w2)) "accepted: second"
  let w3 ← send m b.pub (idOf 1) "same id, other sender"
  checkEq "Mallory's number 0 is accepted after Alice's" (verdict (receive b bobsContacts created after.get w3))
    "accepted: same id, other sender"
  -- Out of order: Alice's number 2 while Bob expects 1.
  let w4 ← send a b.pub (idOf 4) "third" (seq := 2)
  expectRejected "out of order (number 2 before number 1)" (receive b bobsContacts created after.get w4) 6
    (· matches .early 1 2) "message 2 has not arrived"
  checkEq "early: checks 1-5 still hold, so the client can hold it"
    ((authenticate b bobsContacts w4).toOption.map (·.seq)) (some 2)
  -- An old number with a fresh signature (a different message): refused as a replay too.
  let w5 ← send a b.pub (idOf 5) "another number 0" (seq := 0)
  expectRejected "an old number, newly signed" (receive b bobsContacts created after.get w5) 6 (· matches .replay)
  -- Check 7 (Stage 36): the receiver's window around its clock.
  expectRejected "stale (received more than 30 days after it was signed)"
    (receive b bobsContacts (created + maxAge + 1) z w) 7 (· matches .stale) "30 days"
  checkEq "received exactly 30 days after: accepted" (verdict (receive b bobsContacts (created + maxAge) z w))
    "accepted: meet at noon"
  expectRejected "from the future (signed more than 5 minutes after the receiver's clock)"
    (receive b bobsContacts (created - maxSkew - 1) z w) 7 (· matches .fromTheFuture)
  checkEq "signed 5 minutes ahead: accepted" (verdict (receive b bobsContacts (created - maxSkew) z w))
    "accepted: meet at noon"

  -- The counters' JSON form.
  let c : Counters := after.set (fingerprint m.pub) 7
  checkEq "counters reload unchanged" (Counters.fromJson? c.toJson |>.toOption) (some c)
  check "malformed counters are refused"
    ((Lean.Json.parse "[[\"zz\",1]]").toOption.bind (Counters.fromJson? · |>.toOption)).isNone

end LeanChat.Test.Protocol.Attacks
