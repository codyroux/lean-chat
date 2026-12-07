import LeanChat.Security.Abstraction
import Test.Protocol.Attacks

/-!
The abstraction of a run (Stage 38, `Security.Abstraction`), on a real run.

The run, oldest first: Alice sends Bob "hello Bob" (positions 0, 1: `sent`, `wire`); Bob accepts it
(2); the attacker, who has Mallory's key, sends Bob its own "hello Bob" with the same id (3: `wire`);
Bob accepts it (4); Bob skips Alice's messages up to number 3 (5); Alice's key signs a document
outside lean-chat (6); Alice sends number 1 (7, 8). Every message is made by `Concrete.compose` and
accepted by `Concrete.receive`, with the counters `Exec` gives.

`simulation-abstract`:
* `obs_abstract`: the abstraction, concretized by `concretize`, observes the run's events.
* D15: Alice's message is delivered with the indices of her send; Mallory's, with the same id and
  body bytes, with fresh indices of its own step, which the abstraction `gen`s just before.
  `concretize` maps both texts to the same bytes.
* `used_abstract_below`: for every prefix of the run, every index in its abstraction is below its
  length.
* `nextIn_abstract`, `sentCount_abstract`: the counters agree.
* `readingAt`: Alice's bytes, read at Bob's step and again later (a replay), are the term the
  abstraction's `says` holds (her session key found by `sendKeyAt`); Mallory's read with the indices
  of their own step; Alice's signed envelope re-encrypted to Bob under a new session key reads with
  her send's nonce and text but a fresh session key (Stage 40: a session key is a send's only with
  that send's envelope).
* Each `sent` event occurs once, and a send's bytes are the next event (`Exec.count_sent_le_one`,
  `Exec.send_at`).
* `wire` adds nothing; `outside` adds an `oracle` signature.
-/

namespace LeanChat.Test.Model.Abstraction
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Security
open LeanChat.Test.Protocol.Attacks (alice mallory idOf text rnd orThrow)
open LeanChat.Test.Unit.KeyGen (bob created)
open LeanChat.Test.Unit.Message (seedOf)

/-- A deployment of the keys `ks`, with `bad`'s key leaked and everyone else honest. -/
def worldOf (ks : List SecretKeyBlock) (bad : Fpr) (contacts : Fpr → Contacts) : World where
  secretKey f := ks.find? (fingerprint ·.pub == f)
  named f sk h := by simpa using List.find?_some h
  honest f := f ≠ bad
  leaked f := f = bad
  contacts := contacts
  owner f := (ks.findIdx (fingerprint ·.pub == f))

/-- The nonce, text and session-key indices in a term. -/
def indices : Model.Msg → List Nat
  | .nonce n | .text n | .key (.sess n) => [n]
  | .mpair x y => indices x ++ indices y
  | .crypt (.sess n) x => n :: indices x
  | .crypt _ x | .sign _ x => indices x
  | _ => []

def Model.Event.indices : Model.Event → List Nat
  | .says _ _ x | .gen x => Abstraction.indices x
  | .sent _ _ n _ _ t | .delivered _ _ n _ _ t _ => [n, t]
  | .skipped .. | .adopted .. => []

def suite : Suite := .mk "simulation-abstract" do
  let a ← alice
  let b ← bob
  let m ← mallory
  let (fa, fb, fm) := (fingerprint a.pub, fingerprint b.pub, fingerprint m.pub)
  let contacts : Fpr → Contacts := fun f =>
    if f == fa then [pin b.pub] else if f == fb then [pin a.pub, pin m.pub] else []
  let w := worldOf [a, b, m] fm contacts
  let deliver (evs : List CEvent) (x : List UInt8) : IO (List CEvent) := do
    match receive b (contacts fb) created (nextOf evs fb) x with
    | .ok e => pure (.delivered fb e.fromFpr e.msgId e.seq e.timestamp e.body created :: evs)
    | .error r => throw (IO.userError s!"Bob refused, check {r.check}")
  -- 0, 1: Alice sends number 0.
  let r0 ← rnd
  let x0 ← orThrow "compose" (compose a b.pub (idOf 1) 0 created r0 (text "hello Bob"))
  let evs1 : List CEvent := [.wire x0, .sent fa fb (idOf 1) 0 created (text "hello Bob")]
  -- 2: Bob accepts it.
  let evs2 ← deliver evs1 x0
  -- 3, 4: the attacker's "hello Bob" from Mallory, same id; Bob accepts it.
  let y ← orThrow "compose" (compose m b.pub (idOf 1) 0 created (← rnd) (text "hello Bob"))
  let evs3 : List CEvent := .wire y :: evs2
  let evs4 ← deliver evs3 y
  -- 5: Bob skips Alice up to 3; 6: Alice's key signs outside lean-chat.
  let some sig := OpenPGP.sign (← seedOf a) 0x00 8 [] [] (text "a document")
    | throw (IO.userError "sign failed")
  let evs6 : List CEvent := .outside fa sig :: .skipped fb fa 3 :: evs4
  -- 7, 8: Alice sends number 1.
  let x1 ← orThrow "compose" (compose a b.pub (idOf 2) 1 created (← rnd) (text "again"))
  let evs : List CEvent := .wire x1 :: .sent fa fb (idOf 2) 1 created (text "again") :: evs6
  let abs := abstract evs
  let named (s : String) : String :=
    [(fa, "Alice"), (fb, "Bob"), (fm, "Mallory")].foldl
      (fun s (f, n) => s.replace s!"(user {fprCode f})" n |>.replace s!"user {fprCode f}" n) s
  IO.println "    the abstraction, newest first (agents by name):"
  for ev in abs do IO.println s!"      {named (toString ev)}"
  let (A, B, M) := (agentOf fa, agentOf fb, agentOf fm)
  let γ := concretize evs
  check "obs_abstract: the abstraction observes the run's events"
    (evs.filterMap CEvent.obs == abs.filterMap γ.obs)
  check "the run has nine events, the abstraction the expected fourteen"
    (evs.length == 9 && abs.length == 14)
  -- D15.
  check "Alice's message is delivered with the indices of her send (0)"
    (abs.contains (.delivered B A 0 0 created 0 created) && abs.contains (.sent A B 0 0 created 0))
  check "Mallory's message, same id and body, is delivered with fresh indices of its step (4)"
    (abstract evs4 == .delivered B M 4 0 created 4 created :: (gens 4 ++ abstract evs3))
  check "concretize maps both texts, and both nonces, to the same bytes"
    (γ.text 0 == text "hello Bob" && γ.text 4 == text "hello Bob" && γ.nonce 0 == idOf 1 &&
      γ.nonce 4 == idOf 1)
  -- Freshness.
  check "used_abstract_below: in every prefix, every index is below the prefix's length"
    ((List.range (evs.length + 1)).all fun i => let p := evs.drop i; (abstract p).all fun ev => (Model.Event.indices ev).all (· < p.length))
  -- Counters.
  checkEq "nextIn_abstract: Bob expects 3 from Alice (after the skip), as the run says"
    (Model.nextIn abs B A, nextOf evs fb fa) (3, 3)
  checkEq "nextIn_abstract: Bob expects 1 from Mallory"
    (Model.nextIn abs B M, nextOf evs fb fm) (1, 1)
  checkEq "sentCount_abstract: Alice sent Bob two messages"
    ((Model.sentSeq abs A B).length, sentCount evs fa fb) (2, 2)
  -- Reading at a step.
  checkEq "sendKeyAt: the session key of the send at 0, read from its bytes, is the one Alice chose"
    (sendKeyAt w evs fb 0) (some (Bytes.toList r0.sessionKey.val))
  checkEq "sendKeyAt: no bytes after the last position" (sendKeyAt w evs fb 8) none
  checkEq "readingAt: Alice's bytes, read at Bob's step, are the term of her send"
    (readWire (readingAt w evs1) b x0).toOption (some (sentTerm A B 0 0 created))
  check "readingAt: the same bytes read at a later step are still that term (a replay)"
    ((readWire (readingAt w evs) b x0).toOption == some (sentTerm A B 0 0 created))
  checkEq "readingAt: Mallory's bytes read with the indices of their step"
    (readWire (readingAt w evs3) b y).toOption
    (some (Model.Sym.sealed B 4 (Model.Sym.chatSig M (Model.Sym.encodeEnv ⟨M, B, 4, 0, created, 4⟩))))
  let s0 ← orThrow "open" (unsealBytes b x0)
  let reenc ← orThrow "re-seal" (sealSigned b.pub (← rnd) s0)
  checkEq "readingAt: Alice's envelope re-encrypted to Bob reads with her indices, a fresh session key"
    (readWire (readingAt w evs) b reenc).toOption
    (some (Model.Sym.sealed B 9 (Model.Sym.chatSig A (Model.Sym.encodeEnv ⟨A, B, 0, 0, created, 0⟩))))
  -- Each send once, and its bytes next.
  check "Exec.count_sent_le_one: each sent event occurs once"
    (evs.all fun ev => match ev with | .sent .. => evs.count ev == 1 | _ => true)
  check "Exec.send_at: the bytes after each sent event are a wire event"
    ([0, 7].all fun j => match evs.reverse[j + 1]? with | some (CEvent.wire _) => true | _ => false)
  -- Steps without a message.
  check "wire adds nothing" (abstract evs3 == abstract evs2)
  check "outside adds an oracle signature"
    (abstract evs6 == .says A .spy (oracleSig A) :: .skipped B A 3 :: abstract evs4)

/-- Pins in the run (Stage 44): Alice sends; she rotates to a new key and Bob adopts it; her old key
    is no longer pinned (a message from it is refused at check 2), her new one is (its first message
    is delivered); Bob unpins Mallory, whose message is then refused. -/
def pinsSuite : Suite := .mk "simulation-pins" do
  let a ← alice
  let b ← bob
  let m ← mallory
  let a2 ← KeyGen.generateIO (Bytes.toList (Bytes.ofString "Alice <alice@example.org>"))
  let (fa, fa2, fb, fm) := (fingerprint a.pub, fingerprint a2.pub, fingerprint b.pub, fingerprint m.pub)
  let contacts : Fpr → Contacts := fun f =>
    if f == fa ∨ f == fa2 then [pin b.pub] else if f == fb then [pin a.pub, pin m.pub] else []
  let w0 := worldOf [a, a2, b, m] fm contacts
  -- Alice's two keys are one person's (Stage 45).
  let w : World := { w0 with owner := fun f => if f == fa2 then w0.owner fa else w0.owner f }
  let verdict (evs : List CEvent) (x : List UInt8) : Except Nat ByteEnvelope :=
    (receive b (pinsOf w evs fb) created (nextOf evs fb) x).mapError (·.check)
  let deliver (evs : List CEvent) (x : List UInt8) : IO (List CEvent) := do
    match verdict evs x with
    | .ok e => pure (.delivered fb e.fromFpr e.msgId e.seq e.timestamp e.body created :: evs)
    | .error n => throw (IO.userError s!"Bob refused, check {n}")
  let x0 ← orThrow "compose" (compose a b.pub (idOf 1) 0 created (← rnd) (text "from my first key"))
  let evs2 ← deliver [.wire x0, .sent fa fb (idOf 1) 0 created (text "from my first key")] x0
  -- Alice rotates; Bob adopts.
  let n ← orThrow "rotate" (a.rotateTo a2.pub created)
  let evs4 : List CEvent := .wire n.serialize :: .rotated fa fa2 :: evs2
  check "the notice verifies under Bob's pin for Alice"
    ((((pinsOf w evs4 fb).lookup fa).map fun k => (verifyRotation k a2.pub n).toBool) == some true)
  let evs5 : List CEvent := .adopted fb fa fa2 :: evs4
  check "after the adoption: Alice's old key is not pinned, her new one is"
    (((pinsOf w evs5 fb).lookup fa).isNone && ((pinsOf w evs5 fb).lookup fa2).isSome)
  check "every pin is the deployment's key of its fingerprint (pins_genuine)"
    ((pinsOf w evs5 fb).all fun (f, k) => fingerprint k == f && (w.secretKey f).isSome)
  check "PinsOwned: every pin Bob holds belongs to someone he pinned out of band"
    ((pinsOf w evs5 fb).all fun (f, _) => (w.contacts fb).any fun (f₀, _) => w.owner f == w.owner f₀)
  check "and Alice's new key is hers" (w.owner fa2 == w.owner fa && w.owner fa != w.owner fm)
  let old ← orThrow "compose" (compose a b.pub (idOf 2) 1 created (← rnd) (text "old key, after"))
  checkEq "a message from Alice's old key after the adoption: refused at check 2 (no_delivery_after_unpin)"
    (verdict evs5 old |>.toOption.isSome, match verdict evs5 old with | .error k => k | _ => 0) (false, 2)
  let x2 ← orThrow "compose" (compose a2 b.pub (idOf 3) 0 created (← rnd) (text "from my new key"))
  let evs6 ← deliver evs5 x2
  check "her first message with the new key (number 0) is delivered"
    (match evs6.head? with | some (.delivered _ f _ 0 _ _ _) => f == fa2 | _ => false)
  -- Bob unpins Mallory.
  let evs7 : List CEvent := .unpinned fb fm :: evs6
  let y ← orThrow "compose" (compose m b.pub (idOf 4) 0 created (← rnd) (text "Mallory"))
  checkEq "after unpinning Mallory, his message is refused at check 2"
    (match verdict evs7 y with | .error k => k | .ok _ => 0) 2
  -- The bridge.
  check "obs_abstract, with rotated and adopted observed"
    (evs7.filterMap CEvent.obs == (abstract evs7).filterMap (concretize evs7).obs &&
      (evs7.filterMap CEvent.obs).contains (.rotated fa fa2) &&
      (evs7.filterMap CEvent.obs).contains (.adopted fb fa fa2))
  check "the rotation is the notice term in the abstraction; the adoption is adopted; unpin is nothing"
    ((abstract evs7).contains (.says (agentOf fa) .spy (Model.rotSig (agentOf fa) (agentOf fa2))) &&
      (abstract evs7).contains (.adopted (agentOf fb) (agentOf fa) (agentOf fa2)) &&
      abstract evs7 == abstract evs6)

end LeanChat.Test.Model.Abstraction
