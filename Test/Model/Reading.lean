import LeanChat.Security.Reading
import Test.Protocol.Attacks

/-!
Reading messages as terms (Stage 37, `Security.Reading`), on real messages.

`simulation-read`:
* `compose_read`: an honest message from Alice to Bob reads, with Bob's key, as exactly what
  `Core.compose Symbolic` composes, with the session key the sender chose.
* `receive_read`: the client accepts it, and the symbolic receiver accepts its reading with the read
  envelope.
* Messages the client refuses are refused the same way when read, or do not read at all:
  - a message to Carol, and a tampered one: no reading (decryption and the MDC fail);
  - Alice's signed envelope forwarded to Carol: read with Carol's key, refused by check 5;
  - a signature without the chat tag: reads with `tag (other 0)`, refused by check 3;
  - a message ahead of the expected number: `early` on both sides.
* Fingerprints as agents: `fprOf (agentOf f) = f` on the test keys, and distinct keys are distinct
  agents.
-/

namespace LeanChat.Test.Model.Reading
open LeanChat LeanChat.Test LeanChat.OpenPGP LeanChat.Protocol LeanChat.Protocol.Concrete LeanChat.Security
open LeanChat.Test.Protocol.Attacks (alice carol mallory send idOf text rnd orThrow signedWith z)
open LeanChat.Test.Unit.KeyGen (bob created)

/-- A reading for the tests that keeps something of each value: the first byte of the id, the length
    of the body, the first byte of the session key. -/
def ρ : Reading :=
  ⟨fun e => (e.msgId.headD 0).toNat, fun e => e.body.length, fun k _ => (k.headD 0).toNat⟩

/-- The symbolic contacts of concrete contacts: each pinned fingerprint's agent, pinned to itself. -/
def symContacts (cs : Contacts) (a : Model.Agent) : Option Model.Agent :=
  if (cs.lookup (fprOf a)).isSome then some a else none

/-- The symbolic receiver, run on what `w` reads as, for `b` with contacts `cs` at `now`, expecting
    `next` from everyone: the read envelope, or the check that refused. -/
def symbolicVerdict (b : SecretKeyBlock) (cs : Contacts) (next : Nat) (w : List UInt8) :
    Except String (Except Nat Model.Sym.Env) := do
  let X ← readWire ρ b w
  return match Core.receive Model.Symbolic (agentOf (fingerprint b.pub)) (symContacts cs) (window created)
      (fun _ => next) X with
    | .ok e => .ok e
    | .error r => .error r.check

/-- The concrete receiver: the read envelope of what it accepts, or the check that refused. -/
def concreteVerdict (b : SecretKeyBlock) (cs : Contacts) (next : Nat) (w : List UInt8) :
    Except Nat Model.Sym.Env :=
  match receive b cs created (fun _ => next) w with
  | .ok e => .ok (ρ.env e)
  | .error r => .error r.check

def show' : Except String (Except Nat Model.Sym.Env) → String
  | .error err => s!"does not read: {err}"
  | .ok (.ok _) => "accepted"
  | .ok (.error n) => s!"refused by check {n}"

def suite : Suite := .mk "simulation-read" do
  let a ← alice
  let b ← bob
  let c ← carol
  let m ← mallory
  let cs : Contacts := [pin a.pub, pin m.pub]
  -- compose_read: an honest message, with known randomness.
  let r ← rnd
  let e : ByteEnvelope := ⟨fingerprint a.pub, fingerprint b.pub, idOf 5, 0, created, text "hello Bob"⟩
  let w ← orThrow "compose" (compose a b.pub e.msgId e.seq e.timestamp r e.body)
  checkEq "compose_read: Alice's message reads as the symbolic compose"
    (readWire ρ b w).toOption
    (Core.compose Model.Symbolic (agentOf e.fromFpr) (agentOf e.toFpr) (ρ.nonce e) 0 created
      (ρ.sess (Bytes.toList r.sessionKey.val) e) (ρ.text e)).toOption
  checkEq "the session key read is the one Alice chose"
    ((unsealParts b w).toOption.map (·.1)) (some (Bytes.toList r.sessionKey.val))
  -- receive_read: accepted on both sides, with the same (read) envelope.
  checkEq "receive_read: the client accepts it" (concreteVerdict b cs 0 w) (.ok (ρ.env e))
  checkEq "receive_read: the symbolic receiver accepts its reading, with the read envelope"
    (symbolicVerdict b cs 0 w).toOption (some (.ok (ρ.env e)))
  -- Messages the client refuses.
  let toCarol ← send a c.pub (idOf 6) "for Carol"
  let noRead (name : String) (x : List UInt8) : TestM Unit := do
    let v := symbolicVerdict b cs 0 x
    IO.println s!"    {name}: {show' v}"
    check s!"{name}: refused by the client at check 1, and does not read"
      (concreteVerdict b cs 0 x matches .error 1 && v matches .error _) (show' v)
  noRead "a message to Carol, read with Bob's key" toCarol
  noRead "tampered encrypted data" (w.set (w.length / 2) (w.getD (w.length / 2) 0 ^^^ 0x04))
  let sameCheck (name : String) (who : SecretKeyBlock) (cs' : Contacts) (next : Nat) (x : List UInt8)
      (n : Nat) : TestM Unit := do
    let v := symbolicVerdict who cs' next x
    IO.println s!"    {name}: client refused by check {match concreteVerdict who cs' next x with
      | .error k => toString k | .ok _ => "none"}; reading {show' v}"
    check s!"{name}: refused by check {n} on both sides"
      ((match concreteVerdict who cs' next x with | .error k => k == n | .ok _ => false) &&
        (match v with | .ok (.error k) => k == n | _ => false)) (show' v)
  -- Forwarding: Alice's signed envelope to Bob, re-sealed to Carol.
  let s ← orThrow "open" (unsealBytes b w)
  let fwd ← orThrow "re-seal to Carol" (sealSigned c.pub (← rnd) s)
  sameCheck "forwarded to Carol (read with Carol's key)" c [pin a.pub] 0 fwd 5
  -- No chat tag.
  let env ← orThrow "encode" (encodeEnvelope { e with msgId := idOf 9 })
  let untagged ← signedWith a b.pub [Subpacket.issuerFingerprint (Bytes.toList a.pub.primary.fingerprint),
    Subpacket.creationTime created] [] env
  check "no chat tag: reads with tag (other 0)"
    (match readWire ρ b untagged with
     | .ok (.mpair _ (.crypt _ (.sign _ (.mpair (.tag (.other 0)) _)))) => true
     | _ => false)
  sameCheck "no chat tag" b cs 0 untagged 3
  -- Ahead of the expected number.
  let ahead ← orThrow "compose" (compose a b.pub (idOf 10) 1 created (← rnd) (text "second"))
  sameCheck "number 1 before number 0 (early)" b cs 0 ahead 6
  sameCheck "number 0 again after it was delivered (replay)" b cs 1 w 6
  -- Fingerprints as agents.
  let fprs := [a, b, c, m].map (fingerprint ·.pub)
  check "fprOf (agentOf f) = f for the test keys" (fprs.all fun f => fprOf (agentOf f) == f)
  check "distinct keys are distinct agents" ((fprs.map agentOf).Nodup)

end LeanChat.Test.Model.Reading
