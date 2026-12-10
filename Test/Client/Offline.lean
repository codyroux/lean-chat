import LeanChat.Client.Commands
import Test.Framework
import Test.Util
import Test.Unit.KeyGen
import Test.Unit.Message
import Test.Protocol.Attacks

/-!
The client store and offline mode (Stage 15).

* `keycheck`: which keys `contact add` and `seal` accept: lean-chat's and gpg's keys; expired keys,
  subkeys and self-signatures; broken, third-party and missing signatures; keys that may not sign or
  have no encryption subkey; a renewed self-signature replacing an expired one.
* `client-state`: the pure `accept` (deliveries, replays, the invariant), and the file formats.
* `offline-chat`: the commands, in process, in a temporary home: keys, contacts (fingerprint checks),
  seal, open, a message opened twice is shown once and then reported as a replay.
* `fault-injection`: a crash at each step of saving the state never leaves a profile that would
  accept, or show, a shown message again; files are never left partly written.
* `profile-lock`: while one process holds a profile, a second `lean-chat` process is refused.
-/

namespace LeanChat.Test.Client.Offline
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Crypto LeanChat.Protocol LeanChat.Protocol.Concrete
open LeanChat.Client
open LeanChat.Test.Unit.KeyGen (bob created contains)
open LeanChat.Test.Unit.Message (dana seedOf)
open LeanChat.Test.Protocol.Attacks (alice carol mallory text idOf orThrow)

def day : Nat := 86400

def errOf {α : Type} : Except String α → String
  | .ok _ => "ok"
  | .error e => e

/-- Bob's public key with its user ID certification replaced by one with these hashed subpackets
    (plus `extra` signatures after it). -/
def recert (b : SecretKeyBlock) (hashed : List RawSubpacket) (extra : List Packet := []) : IO KeyBlock := do
  let seed ← seedOf b
  let some (uid, _) := b.pub.userIds.head? | throw (IO.userError "no user ID")
  let some cert := OpenPGP.sign seed 0x13 8 hashed (issuerHints b.pub.primary)
      (userIdHashInput b.pub.primary uid)
    | throw (IO.userError "sign failed")
  return { b.pub with userIds := [(uid, ⟨2, cert.serialize⟩ :: extra)] }

/-- Bob's public key with its subkey binding replaced by one with these hashed subpackets. -/
def rebind (b : SecretKeyBlock) (hashed : List RawSubpacket) : IO KeyBlock := do
  let seed ← seedOf b
  let some (sub, _) := b.pub.subkeys.head? | throw (IO.userError "no subkey")
  let some binding := OpenPGP.sign seed 0x18 8 hashed (issuerHints b.pub.primary)
      (subkeyHashInput b.pub.primary sub)
    | throw (IO.userError "sign failed")
  return { b.pub with subkeys := [(sub, [⟨2, binding.serialize⟩])] }

def readKeyFile (rel : String) : IO KeyBlock := do
  orThrow rel (readKeyBlock (← IO.FS.readBinFile (fixture rel)))

def keycheckSuite : Suite := .mk "keycheck" do
  let b ← bob
  let now := created + day
  for (name, k) in [("Bob", b), ("Dana", ← dana), ("Alice", ← alice)] do
    checkEq s!"{name}'s key (lean-chat) is usable" (errOf (checkKey k.pub now)) "ok"
    checkEq s!"{name}'s key: the encryption subkey" (checkKey k.pub now |>.toOption) (k.pub.encryptionKey.toOption)
  let gpgAlice ← readKeyFile "gpg/alice-pub.asc"
  checkEq "gpg's key (Alice, ed25519 + cv25519) is usable" (errOf (checkKey gpgAlice (gpgAlice.primary.created + day))) "ok"
  -- Expiration of the key, as lean-chat's keygen writes it.
  let params := (LeanChat.Test.Unit.KeyGen.bobParams).map fun p => { p with expires := 30 * day }
  let some expiring := params.bind KeyGen.generate | check "generate" false
  checkEq "a key expiring in 30 days: usable after 29" (errOf (checkKey expiring.pub (created + 29 * day))) "ok"
  check "a key expiring in 30 days: refused after 31"
    (contains (errOf (checkKey expiring.pub (created + 31 * day))) "expired on 2026-01-31") (errOf (checkKey expiring.pub (created + 31 * day)))
  let primary := b.pub.primary
  let certWith (more : List RawSubpacket) :=
    [Subpacket.issuerFingerprint (Bytes.toList primary.fingerprint), Subpacket.creationTime created] ++ more
  -- An expired self-signature.
  let k1 ← recert b (certWith [Subpacket.sigExpiration (10 * day), Subpacket.keyFlags 0x03])
  checkEq "self-signature expiring in 10 days: usable after 9" (errOf (checkKey k1 (created + 9 * day))) "ok"
  check "self-signature expiring in 10 days: refused after 11"
    (contains (errOf (checkKey k1 (created + 11 * day))) "self-signature") (errOf (checkKey k1 (created + 11 * day)))
  -- A renewed self-signature: the newest one counts.
  let some uid := b.pub.userIds.head?.map (·.1) | check "uid" false
  let some old := OpenPGP.sign (← seedOf b) 0x13 8 (certWith [Subpacket.keyExpiration day, Subpacket.keyFlags 0x03])
      (issuerHints primary) (userIdHashInput primary uid) | check "sign" false
  let some renewed := OpenPGP.sign (← seedOf b) 0x13 8
      ([Subpacket.issuerFingerprint (Bytes.toList primary.fingerprint), Subpacket.creationTime (created + 5 * day),
        Subpacket.keyFlags 0x03]) (issuerHints primary) (userIdHashInput primary uid) | check "sign" false
  let k2 := { b.pub with userIds := [(uid, [⟨2, old.serialize⟩, ⟨2, renewed.serialize⟩])] }
  checkEq "a key that expired after a day, renewed on day 5 without expiry: usable on day 10"
    (errOf (checkKey k2 (created + 10 * day))) "ok"
  let k2' := { b.pub with userIds := [(uid, [⟨2, old.serialize⟩])] }
  check "the same key without the renewal: refused" (contains (errOf (checkKey k2' (created + 10 * day))) "expired")
  -- Not allowed to sign.
  let k3 ← recert b (certWith [Subpacket.keyFlags Subpacket.flagCertify])
  check "a primary key that may only certify: refused" (contains (errOf (checkKey k3 now)) "not allowed to sign")
  -- An expired encryption subkey.
  let k4 ← rebind b ([Subpacket.issuerFingerprint (Bytes.toList primary.fingerprint), Subpacket.creationTime created,
    Subpacket.keyExpiration (2 * day), Subpacket.keyFlags 0x0C])
  checkEq "encryption subkey expiring after 2 days: usable after 1" (errOf (checkKey k4 now)) "ok"
  check "encryption subkey expiring after 2 days: refused after 3"
    (contains (errOf (checkKey k4 (created + 3 * day))) "encryption subkey") (errOf (checkKey k4 (created + 3 * day)))
  -- No encryption subkey.
  check "no encryption subkey: refused"
    (contains (errOf (checkKey { b.pub with subkeys := [] } now)) "no usable encryption subkey")
  -- A broken self-signature.
  let some (_, [certPacket]) := b.pub.userIds.head? | check "cert" false
  let broken : Packet := ⟨2, certPacket.body.set (certPacket.body.length - 5) (certPacket.body.getD (certPacket.body.length - 5) 0 ^^^ 1)⟩
  check "a broken self-signature: refused"
    (errOf (checkKey { b.pub with userIds := [(uid, [certPacket, broken])] } now) != "ok")
  -- A certification by someone else (Mallory) on Bob's user ID.
  let m ← mallory
  let some third := OpenPGP.sign (← seedOf m) 0x10 8
      [Subpacket.issuerFingerprint (Bytes.toList m.pub.primary.fingerprint), Subpacket.creationTime created]
      (issuerHints m.pub.primary) (userIdHashInput primary uid) | check "sign" false
  check "a third-party certification: refused (lean-chat does not interpret them)"
    (errOf (checkKey { b.pub with userIds := [(uid, [certPacket, ⟨2, third.serialize⟩])] } now) != "ok")
  -- A direct-key signature (as a revocation would be).
  check "a direct-key signature: refused"
    (contains (errOf (checkKey { b.pub with directSigs := [certPacket] } now)) "direct-key")
  -- An encryption key as primary.
  let some (sub, _) := b.pub.subkeys.head? | check "subkey" false
  check "an encryption key as primary key: refused"
    (contains (errOf (checkKey { b.pub with primary := sub } now)) "Ed25519")

/-! ## The pure state -/

def contactOf (name : String) (b : SecretKeyBlock) : Contact :=
  { name, fingerprint := fingerprint b.pub, key := b.pub }

def stateSuite : Suite := .mk "client-state" do
  let a ← alice
  let b ← bob
  let rnd ← EncryptionRandomness.generate
  let w1 ← orThrow "compose" (compose a b.pub (idOf 1) 0 created rnd (text "one"))
  let w2 ← orThrow "compose" (compose a b.pub (idOf 2) 1 created rnd (text "two"))
  let w3 ← orThrow "compose" (compose a b.pub (idOf 3) 2 created rnd (text "three"))
  let cs := [contactOf "alice" a]
  let fb := fingerprint b.pub
  let (st1, d1) := accept b cs (created + 10) {} w1
  check "first message delivered, from 'alice'" (match d1 with
    | .delivered d => d.sender == "alice" && d.env.text == "one"
    | _ => false)
  let (st2, d2) := accept b cs (created + 10) st1 w1
  checkEq "the same message again: rejected as a replay" d2 (.rejected .replay)
  checkEq "a rejection leaves the state unchanged" st2 st1
  let st := acceptAll b cs (created + 10) {} [w1, w1, w2, w1, w2, text "junk"]
  checkEq "acceptAll: two deliveries out of six" (st.messages.map (·.env.text)) ["one", "two"]
  check "acceptAll: the invariant holds" (decide st.Inv)
  checkEq "the number expected next from Alice" (st.next fb (fingerprint a.pub)) 2
  -- Out of order: three, then two, then one. Three and two are held; one releases both, in order.
  let (s1, dA, rA) := receiveOne b cs (created + 10) {} w3
  checkEq "message 3 first: held (message 1 expected)" dA (.held "alice" 0 2)
  checkEq "nothing delivered yet" (rA.length, s1.inbox.length, s1.held.length) (0, 0, 1)
  let (s2, dB, _) := receiveOne b cs (created + 10) s1 w2
  checkEq "message 2: held too" dB (.held "alice" 0 1)
  let (s2', dB', _) := receiveOne b cs (created + 10) s2 w3
  checkEq "message 3 again: held once only" (dB', s2'.held.length) (.held "alice" 0 2, 2)
  checkEq "what is held" (heldReport cs fb s2) ["2 message(s) from alice held: message 1 has not arrived"]
  checkEq "held for a key other than the current one: said so" (heldReport cs [9] s2)
    ["2 message(s) from alice held: message 1 has not arrived (they were sent to a former key of yours)"]
  let (s3, dC, released) := receiveOne b cs (created + 10) s2 w1
  checkEq "message 1: delivered" (match dC with | .delivered d => d.env.text | _ => "") "one"
  checkEq "then the held messages, in order" ((deliveredOf released).map (·.env.text)) ["two", "three"]
  checkEq "the inbox is in order, nothing held" (s3.messages.map (·.env.seq), s3.held.length) ([0, 1, 2], 0)
  check "the invariant holds" (decide s3.Inv)
  checkEq "acceptAll, any order: the same inbox"
    ((acceptAll b cs (created + 10) {} [w3, w2, w3, w1, w1]).messages.map (·.env.text)) ["one", "two", "three"]
  -- Check 7 (Stage 36): a stale message is refused; a held message stale by its turn is dropped.
  checkEq "received more than 30 days after it was signed: refused (stale)"
    (accept b cs (created + maxAge + 1) {} w1).2 (.rejected .stale)
  let wA ← orThrow "compose" (compose a b.pub (idOf 8) 0 (created + maxAge) rnd (text "fresh first"))
  let wB ← orThrow "compose" (compose a b.pub (idOf 9) 1 created rnd (text "old second"))
  let (h1, hd1, _) := receiveOne b cs (created + 10) {} wB
  checkEq "the old second message, early: held" (hd1, h1.held.length) (.held "alice" 0 1, 1)
  let (h2, hd2, rel2) := receiveOne b cs (created + maxAge + 1) h1 wA
  checkEq "the first, fresh: delivered; the held one, stale by now: not shown, reported rejected (D27)"
    ((match hd2 with | .delivered d => d.env.text | _ => ""), rel2.map (match · with
      | .rejected h r => some (h.seq, r) | _ => none), h2.held.length) ("fresh first", [some (1, .stale)], 0)
  checkEq "the receiver's clock is recorded" (h2.messages.map (·.receivedAt)) [created + maxAge + 1]
  -- Skipping (Stage 32): message 1 never arrives; 2 and 3 are held; the skip shows them.
  let fa := fingerprint a.pub
  checkEq "nothing held: no gap to skip" ((skip b cs (created + 10) {} fa).map (·.2.1)) none
  checkEq "nothing held from that sender: no skip" ((State.skipGap s1 cs fb fb).map (·.2)) none
  checkEq "nothing held for that key: no skip" ((State.skipGap s1 cs [9] fa).map (·.2)) none
  match skip b cs (created + 10) s2 fa with
  | some (s4, gap, released) =>
    checkEq "skip: the gap is message 1 (number 0)" gap (0, 1)
    checkEq "skip: then 2 and 3, in order" ((deliveredOf released).map (·.env.text)) ["two", "three"]
    checkEq "the inbox: the skip, then the messages" (s4.inbox.map (·.covers), s4.next fb fa) ([[0], [1], [2]], 3)
    check "the invariant holds after a skip" (decide s4.Inv)
    checkEq "message 1 arriving now: a replay" (accept b cs (created + 10) s4 w1).2 (.rejected .replay)
    checkEq "inbox with a skip: JSON-lines roundtrip" (parseInbox (renderInbox s4.inbox) |>.toOption) (some s4.inbox)
  | none => check "skip with messages held" false
  -- A gap of several: message 3 alone held, 1 and 2 skipped at once.
  match skip b cs (created + 10) s1 fa with
  | some (s5, gap, released) =>
    checkEq "skip of two: the gap is messages 1 and 2" gap (0, 2)
    checkEq "skip of two: message 3 shown" ((deliveredOf released).map (·.env.text)) ["three"]
    check "the invariant holds" (decide s5.Inv)
  | none => check "skip of two" false
  check "an inbox whose skip does not start at the number expected is refused"
    (!decide ({ inbox := [.skip "alice" fa fb 1 3] } : State).Inv)
  check "an empty skip is refused" (!decide ({ inbox := [.skip "alice" fa fb 0 0] } : State).Inv)
  -- The sent counters and the outbox.
  let sst := (({} : State).recordSent (fingerprint b.pub)).recordSent (fingerprint b.pub)
  checkEq "two messages sent to Bob: the next is number 2" (sst.nextSent (fingerprint b.pub)) 2
  checkEq "none sent to Alice" (sst.nextSent (fingerprint a.pub)) 0
  let ob : List Outgoing := [{ to := fingerprint b.pub, name := "bob", seq := 1, message := "-----BEGIN PGP MESSAGE-----" }]
  -- File formats.
  checkEq "sent counters and outbox: JSON roundtrip" (parseSent (renderSent sst.sent ob) |>.toOption)
    (some (sst.sent, ob))
  checkEq "held messages: JSON-lines roundtrip" (parseHeld (renderHeld s2.held) |>.toOption) (some s2.held)
  checkEq "inbox: JSON-lines roundtrip" (parseInbox (renderInbox st.inbox) |>.toOption) (some st.inbox)
  checkEq "inbox: multi-byte text roundtrip"
    ((parseInbox (renderInbox [.message { sender := "x", env := { (st.messages.head?.map (·.env)).get! with body := text "héllo ✓ \"q\"\n2" } }])
      |>.toOption).map fun es => (({ inbox := es } : State).messages.map (·.env.text))) (some ["héllo ✓ \"q\"\n2"])
  let contacts := [contactOf "alice" a, contactOf "bob" b]
  match parseContacts (renderContacts contacts) with
  | .ok cs' =>
    checkEq "contacts: JSON roundtrip (names)" (cs'.map (·.name)) ["alice", "bob"]
    checkEq "contacts: JSON roundtrip (fingerprints)" (cs'.map (·.fingerprint)) (contacts.map (·.fingerprint))
  | .error e => check "contacts parse" false e
  -- A contact whose stored key does not match its pinned fingerprint is refused on loading.
  let bad := renderContacts [{ contactOf "alice" a with key := b.pub }]
  check "contacts: a key that does not match its pinned fingerprint is refused"
    (contains (errOf (parseContacts bad)) "does not have the fingerprint")
  -- Fingerprints as users type them.
  let f := fingerprint a.pub
  checkEq "fingerprint: as shown" (parseFingerprint (showFingerprint f)) (some f)
  checkEq "fingerprint: lower case, no spaces" (parseFingerprint (hexOf f)) (some f)
  checkEq "fingerprint: too short" (parseFingerprint (hexOf (f.take 20))) none
  checkEq "fingerprint: not hex" (parseFingerprint ("zz" ++ (hexOf f).drop 2)) none
  for (n, ok) in [("alice", true), ("bob-2.work_x", true), ("", false), (".hidden", false), ("a/b", false),
                  ("a b", false), ("..", false)] do
    checkEq s!"profile name '{n}'" (profileNameOk n) ok

/-! ## The commands, in process -/

/-- Run an IO action, capturing what it prints to stdout and stderr. -/
def capture {α : Type} (act : IO α) : IO (α × String × String) := do
  let out ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let r ← IO.withStdout (IO.FS.Stream.ofBuffer out) (IO.withStderr (IO.FS.Stream.ofBuffer err) act)
  return (r, String.fromUTF8! (← out.get).data, String.fromUTF8! (← err.get).data)

/-- Run a client command in the home `home`, with the profile `profile`. -/
def lc (home : System.FilePath) (profile : String) (cmd : List String → IO UInt32) (args : List String) :
    IO (UInt32 × String × String) :=
  capture (cmd (args ++ ["--home", home.toString, "--profile", profile]))

def offlineSuite : Suite := .mk "offline-chat" do
  let home ← IO.FS.createTempDir
  let file (n : String) : String := (home / n).toString
  try
    let (c, out, _) ← lc home "alice" Commands.keygen ["Alice <alice@example.org>"]
    checkEq "keygen (alice): exit 0" c 0
    check "keygen prints the lean-chat fingerprint" (contains out "lean-chat fingerprint")
    let (c, _, err) ← lc home "alice" Commands.keygen ["Alice Again <a@example.org>"]
    check "keygen again: refused, the key is kept" (c == 1 && contains err "already has a key") err
    -- Bob's key: the reproducible fixture key, imported.
    let (c, _, _) ← lc home "bob" Commands.keygen ["--import", (fixture "lean-chat/bob.sec.asc").toString]
    checkEq "keygen --import (bob, a secret key file): exit 0" c 0
    let (c, _, err) ← lc home "carol" Commands.keygen ["--import", (fixture "lean-chat/bob.pub.asc").toString]
    check "keygen --import of a public key: refused" (c == 1) err
    let (c, out, _) ← lc home "bob" Commands.whoami []
    check "whoami (bob): the fixture key's fingerprint" (c == 0 && contains out (showFingerprint (fingerprint (← bob).pub))) out
    check "whoami: usable" (contains out "status: usable")
    discard <| lc home "alice" Commands.exportKey ["-o", file "alice.asc"]
    discard <| lc home "bob" Commands.exportKey ["-o", file "bob.asc"]
    let aliceKey ← orThrow "alice.asc" (readKeyBlock (← IO.FS.readBinFile (file "alice.asc")))
    let fa := showFingerprint (fingerprint aliceKey)
    let fb := showFingerprint (fingerprint (← bob).pub)
    -- Contacts.
    let (c, _, err) ← lc home "bob" Commands.contact ["add", "alice", file "alice.asc"]
    check "contact add without --fingerprint: shows it, pins nothing" (c == 1 && contains err fa) err
    let (c, _, err) ← lc home "bob" Commands.contact ["add", "alice", file "alice.asc", "--fingerprint", fb]
    check "contact add with the wrong fingerprint: refused" (c == 1 && contains err "does not have the fingerprint") err
    let (c, _, _) ← lc home "bob" Commands.contact ["add", "alice", file "alice.asc", "--fingerprint", fa]
    checkEq "contact add with the right fingerprint (as shown, with spaces)" c 0
    let (c, _, err) ← lc home "bob" Commands.contact ["add", "alice2", file "alice.asc", "--fingerprint", fa]
    check "the same key under a second name: refused" (c == 1 && contains err "already pinned") err
    let (c, _, _) ← lc home "alice" Commands.contact ["add", "bob", file "bob.asc", "--fingerprint", (hexOf (fingerprint (← bob).pub))]
    checkEq "contact add (lower-case hex fingerprint)" c 0
    let gpgAlice := (fixture "gpg/alice-pub.asc").toString
    let gpgKey ← readKeyFile "gpg/alice-pub.asc"
    let (c, _, err) ← lc home "bob" Commands.contact ["add", "gpgalice", gpgAlice, "--fingerprint", hexOf (fingerprint gpgKey)]
    checkEq "contact add of a gpg-made key" c 0
    unless c == 0 do check "gpg key" false err
    let (_, out, _) ← lc home "bob" Commands.contact ["list"]
    check "contact list" (contains out "alice" && contains out "gpgalice" && contains out fa) out
    -- Seal and open.
    let (c, _, _) ← lc home "alice" Commands.«seal» ["bob", "hello", "Bob", "-o", file "m1.asc"]
    checkEq "seal (alice to bob)" c 0
    let (c, out, _) ← lc home "bob" Commands.«open» [file "m1.asc"]
    check "open (bob): shown, from alice" (c == 0 && contains out "From alice" && contains out "hello Bob") out
    let (c, out, err) ← lc home "bob" Commands.«open» [file "m1.asc"]
    check "open again: rejected as a replay, not shown" (c == 1 && contains err "replay" && !contains out "hello Bob") err
    let (c, _, err) ← lc home "alice" Commands.«open» [file "m1.asc"]
    check "the sender cannot open it" (c == 1 && contains err "not encrypted to this key") err
    let (c, _, _) ← lc home "bob" Commands.«seal» ["gpgalice", "to gpg", "-o", file "m-gpg.asc"]
    checkEq "seal to a gpg-made key" c 0
    let (c, _, err) ← lc home "alice" Commands.«seal» ["nobody", "x"]
    check "seal to an unknown contact: refused" (c == 1 && contains err "no contact named") err
    let (c, _, err) ← lc home "alice" Commands.«seal» ["bob", "-o"]
    check "usage error: exit 2" (c == 2) err
    -- Out of order: Alice seals messages 2 and 3; Bob opens 3 first (held), then 2 (both shown).
    discard <| lc home "alice" Commands.«seal» ["bob", "number two", "-o", file "mA.asc"]
    discard <| lc home "alice" Commands.«seal» ["bob", "number three", "-o", file "mB.asc"]
    let (c, out, err) ← lc home "bob" Commands.«open» [file "mB.asc"]
    check "open message 3 first: held, not shown"
      (c == 0 && contains err "held" && contains err "message 2 has not arrived" && !contains out "number three") err
    let (c, out, _) ← lc home "bob" Commands.«open» [file "mA.asc"]
    check "open message 2: shown, then message 3"
      (c == 0 && contains out "number two" && contains out "number three" &&
        (out.splitOn "number two").head!.length < (out.splitOn "number three").head!.length) out
    let (c, _, err) ← lc home "bob" Commands.«open» [file "mB.asc"]
    check "message 3 again: a replay" (c == 1 && contains err "replay") err
    -- Message 4 is lost: Bob opens message 5 (held), then skips message 4 (Stage 32).
    let (c, _, err) ← lc home "bob" Commands.«skip» ["alice"]
    check "skip with nothing held: refused" (c == 1 && contains err "no gap to skip") err
    discard <| lc home "alice" Commands.«seal» ["bob", "number four, lost", "-o", file "mC.asc"]
    discard <| lc home "alice" Commands.«seal» ["bob", "number five", "-o", file "mD.asc"]
    let (c, _, err) ← lc home "bob" Commands.«open» [file "mD.asc"]
    check "message 5: held (message 4 missing)" (c == 0 && contains err "message 4 has not arrived") err
    let (c, out, err) ← lc home "bob" Commands.«skip» ["alice"]
    check "skip alice: message 4 skipped, message 5 shown"
      (c == 0 && contains out "skipped message 4 from alice: it never arrived" && contains out "number five") (out ++ err)
    let (c, out, err) ← lc home "bob" Commands.«open» [file "mC.asc"]
    check "the skipped message arriving late: a replay, not shown"
      (c == 1 && contains err "replay" && !contains out "number four") (out ++ err)
    let (c, _, err) ← lc home "bob" Commands.«skip» ["nobody"]
    check "skip an unknown contact: refused" (c == 1 && contains err "no contact named") err
    -- Bob removes Alice: her next message is from an unknown sender.
    discard <| lc home "alice" Commands.«seal» ["bob", "second", "-o", file "m2.asc"]
    let (c, _, _) ← lc home "bob" Commands.contact ["remove", "alice"]
    checkEq "contact remove" c 0
    let (c, _, err) ← lc home "bob" Commands.«open» [file "m2.asc"]
    check "after removing alice: her message is from an unknown sender" (c == 1 && contains err "not one of your contacts") err
    -- The profile on disk.
    let p ← Profile.resolve (some home.toString) (some "bob")
    let st ← p.loadState
    checkEq "bob's inbox on disk" (st.messages.map (·.env.text))
      ["hello Bob", "number two", "number three", "number five"]
    check "bob's inbox is in order with the skip, and he expects message 6 from alice"
      (decide st.Inv && st.next (fingerprint (← bob).pub) (fingerprint aliceKey) == 5 && st.held.isEmpty &&
        st.inbox.length == 5)
    let pa ← Profile.resolve (some home.toString) (some "alice")
    checkEq "alice's next number for bob (six sealed)" ((← pa.loadState).nextSent (fingerprint (← bob).pub)) 6
  finally
    IO.FS.removeDirAll home

/-! ## Fault injection -/

def faultSuite : Suite := .mk "fault-injection" do
  let a ← alice
  let b ← bob
  let rnd ← EncryptionRandomness.generate
  let t ← KeyGen.now
  let earlier ← orThrow "compose" (compose a b.pub (idOf 1) 0 t rnd (text "earlier"))
  let w ← orThrow "compose" (compose a b.pub (idOf 2) 1 t rnd (text "the message"))
  let points : List (String × Crash) := [
    ("writing the inbox's temporary file", { inbox := some .writingTemp }),
    ("before renaming the inbox", { inbox := some .beforeRename }),
    ("after renaming the inbox", { inbox := some .afterRename }),
    ("writing the held messages' temporary file", { held := some .writingTemp }),
    ("before renaming the held messages", { held := some .beforeRename }),
    ("after renaming the held messages", { held := some .afterRename })]
  for (where_, crash) in points do
    let home ← IO.FS.createTempDir
    try
      let p ← Profile.resolve (some home.toString) (some "bob")
      p.ensureDir
      p.saveSecret b
      p.saveContacts [contactOf "alice" a]
      -- An earlier message, so the crash happens while replacing existing files.
      discard <| p.acceptMessage earlier
      let crashed ← try discard (p.acceptMessage w crash); pure false catch _ => pure true
      check s!"crash {where_}: the crash happened" crashed
      -- What a new process finds.
      let st ← p.loadState
      check s!"crash {where_}: the profile loads, consistent" (decide st.Inv)
      let key := (fingerprint a.pub, fingerprint b.pub, 1)
      let inInbox := st.messages.any (·.key == key)
      check s!"crash {where_}: the counter is the inbox's"
        (st.next (fingerprint b.pub) (fingerprint a.pub) == if inInbox then 2 else 1)
      check s!"crash {where_}: the earlier message is still there" (st.messages.any (·.env.text == "earlier"))
      -- Opening it again.
      let again ← p.acceptMessage w
      if inInbox then
        checkEq s!"crash {where_}: in the inbox, so opening again is a replay" again.1 (.rejected .replay)
      else
        check s!"crash {where_}: not saved (never shown), so opening again delivers it"
          (again.1 matches .delivered _)
      let st' ← p.loadState
      check s!"crash {where_}: in the end the message is in the inbox exactly once"
        ((st'.messages.filter (·.key == key)).length == 1)
      check s!"crash {where_}: and it is never accepted a third time"
        ((← p.acceptMessage w).1 == .rejected .replay)
      IO.println s!"    crash {where_}: {if inInbox then "in the inbox, its number used" else "nothing saved; delivered when opened again"}"
    finally
      IO.FS.removeDirAll home

/-! ## Archiving the inbox (Stage 35) -/

def archiveSuite : Suite := .mk "archive" do
  let a ← alice
  let b ← bob
  let rnd ← EncryptionRandomness.generate
  let cs := [contactOf "alice" a]
  let fa := fingerprint a.pub
  let fb := fingerprint b.pub
  let t0 ← KeyGen.now
  let ws ← (List.range 4).mapM fun i =>
    orThrow "compose" (compose a b.pub (idOf (40 + i)) i (t0 - 10 + i) rnd (text s!"m{i}"))
  let st := acceptAll b cs (t0 + 10) {} (ws.take 3)
  -- Pure: archiving the first two entries.
  let (st', old) := st.archive 2
  checkEq "two entries archived, one left" (old.length, st'.inbox.length) (2, 1)
  checkEq "the counter is unchanged" (st'.next fb fa) (st.next fb fa)
  check "the invariant holds" (decide st'.Inv)
  checkEq "the archived counter" (st'.archived.get (fa, fb)) 2
  checkEq "message 1 again: a replay" (accept b cs (t0 + 10) st' ws[0]!).2 (.rejected .replay)
  checkEq "message 4: accepted" ((accept b cs (t0 + 10) st' ws[3]!).2 matches .delivered _) true
  checkEq "archiving everything" ((st.archive 10).1.inbox.length, (st.archive 10).1.next fb fa) (0, 3)
  checkEq "older than the second message's time: one entry" (st.olderThan (t0 - 9)) 1
  check "an inbox not starting at the archived number is refused"
    (!decide ({ st' with archived := {} } : State).Inv)
  -- In a profile: `archive --keep 1`, then a replay.
  let home ← IO.FS.createTempDir
  try
    let p ← Profile.resolve (some home.toString) (some "bob")
    p.ensureDir
    p.saveSecret b
    p.saveContacts cs
    for w in ws.take 3 do discard <| p.acceptMessage w
    let (c, out, _) ← lc home "bob" Commands.«archive» ["--keep", "1"]
    check "archive --keep 1: two entries archived" (c == 0 && contains out "archived 2 inbox entries") out
    let st2 ← p.loadState
    checkEq "the inbox keeps the newest" (st2.messages.map (·.env.text)) ["m2"]
    checkEq "the counter survives on disk" (st2.next fb fa) 3
    let archived ← IO.FS.readFile (home / "bob" / "archive.jsonl")
    check "archive.jsonl holds the two older messages" (contains archived "m0" && contains archived "m1") archived
    checkEq "message 1 again: a replay" (← p.acceptMessage ws[0]!).1 (.rejected .replay)
    checkEq "message 4: delivered" ((← p.acceptMessage ws[3]!).1 matches .delivered _) true
    let (c, out, _) ← lc home "bob" Commands.«archive» ["--days", "0"]
    check "archive --days 0: everything older than now" (c == 0 && contains out "archived 2 inbox entries") out
    let (c, _, _) ← lc home "bob" Commands.«archive» ["--keep", "1", "--days", "2"]
    checkEq "--keep and --days together: usage error" c 2
    -- Automatic archiving: 2001 entries (skips, made directly) archived down to 1000 when saved.
    let many : List Entry := (List.range 2001).map fun i => .skip "carol" [7] fb i (i + 1)
    let st3 ← p.loadState
    let big : State := { st3 with inbox := st3.inbox ++ many }
    check "a big inbox: in order" (decide big.Inv)
    let saved ← p.saveReceived big
    checkEq "saved with 1000 entries" saved.inbox.length 1000
    let st4 ← p.loadState
    checkEq "reloaded: 1000 entries, the counters unchanged" (st4.inbox.length, st4.next fb [7], st4.next fb fa)
      (1000, 2001, 4)
  finally
    IO.FS.removeDirAll home

/-! ## The profile lock, across processes -/

def exe : System.FilePath :=
  ".lake" / "build" / "bin" / (if System.Platform.isWindows then "lean-chat.exe" else "lean-chat")

def lockSuite : Suite := .mk "profile-lock" do
  let a ← alice
  let b ← bob
  let home ← IO.FS.createTempDir
  try
    let p ← Profile.resolve (some home.toString) (some "bob")
    p.ensureDir
    p.saveSecret b
    p.saveContacts [contactOf "alice" a]
    let w ← orThrow "compose" (compose a b.pub (idOf 3) 0 (← KeyGen.now) (← EncryptionRandomness.generate) (text "locked?"))
    let msg := home / "m.gpg"
    IO.FS.writeBinFile msg (Bytes.ofList w)
    let run := IO.Process.output { cmd := exe.toString, args := #["open", msg.toString, "--home", home.toString, "--profile", "bob"] }
    check "the lean-chat executable exists" (← exe.pathExists) exe.toString
    let (inner, second) ← p.withLock do
      -- Another lock on the same profile, in this process: refused too.
      let inner ← try discard (p.withLock (pure ())); pure "acquired" catch e => pure (toString e)
      return (inner, ← run)
    check "a second lock in the same process: refused" (contains inner "in use") inner
    check "a second process on the locked profile: refused" (second.exitCode == 1 && contains second.stderr "in use")
      s!"exit {second.exitCode}: {second.stderr}"
    check "it did not show the message" (!contains second.stdout "locked?")
    let third ← run
    check "after the lock is released: the second process opens the message"
      (third.exitCode == 0 && contains third.stdout "locked?") s!"exit {third.exitCode}: {third.stderr}"
    let fourth ← run
    check "and a further process reports a replay" (fourth.exitCode == 1 && contains fourth.stderr "replay")
  finally
    IO.FS.removeDirAll home

end LeanChat.Test.Client.Offline
