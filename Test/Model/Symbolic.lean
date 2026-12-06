import LeanChat.Model.Attacks
import Test.Framework

/-!
The protocol core at the symbolic instance (Stage 25), run: the same `Core.compose` and
`Core.receive` as the client, on Dolev–Yao terms.

`model-symbolic`: an honest message is accepted as composed; each attack of the S14 suite, built
as a term, is rejected by the check that `docs/PLAN.md` §2.2 assigns to it; the three weakened
receivers of `Model.Attacks` accept the attack messages the real one refuses; the honest trace
prints in the notation of the papers.
-/

namespace LeanChat.Test.Model.Symbolic
open LeanChat LeanChat.Test LeanChat.Protocol LeanChat.Model LeanChat.Model.Sym
open LeanChat.Model.Attacks (alice bob carol)

def mallory : Agent := .user 4

/-- Which check of §2.2 refused, or `none` if accepted. -/
def refusedBy : Except Rejection Env → Option Nat
  | .ok _ => none
  | .error r => some r.check

def accepted : Except Rejection Env → Option Env
  | .ok e => some e
  | .error _ => none

def suite : Suite := .mk "model-symbolic" do
  let env : Env := ⟨alice, bob, 1, 0, 0, 1⟩
  let sig := chatSig alice (encodeEnv env)
  let msg := sealed bob 1 sig
  let none' : Agent → Nat := fun _ => 0
  let recv (me : Agent) (contacts : Agent → Option Agent) (next : Agent → Nat) (x : Msg) :=
    Core.receive Symbolic me contacts (window 0) next x
  -- Honest run.
  checkEq "compose gives the sealed chat signature"
    (match Core.compose Symbolic alice bob 1 0 0 1 1 with | .ok x => some x | .error _ => none) (some msg)
  checkEq "honest: accepted as composed" (accepted (recv bob some none' msg)) (some env)
  -- Attacks, each refused by its check.
  checkEq "tampered (another session key on the body): check 1"
    (refusedBy (recv bob some none' ⦃.crypt (.pubEK bob) (.key (.sess 1)), .crypt (.sess 2) sig⦄))
    (some 1)
  checkEq "sealed to Carol, read by Bob: check 1" (refusedBy (recv bob some none' (sealed carol 1 sig)))
    (some 1)
  checkEq "forwarded (Alice→Bob re-sealed to Carol): check 5"
    (refusedBy (recv carol some none' (sealed carol 1 sig))) (some 5)
  checkEq "unknown sender: check 2"
    (refusedBy (recv bob (fun a => if a = alice then none else some a) none' msg)) (some 2)
  checkEq "Mallory signs an envelope naming Alice: check 2"
    (refusedBy (recv bob some none' (sealed bob 1 (chatSig mallory (encodeEnv env))))) (some 2)
  checkEq "Alice's fingerprint pinned to Mallory's key: check 4"
    (refusedBy (recv bob (fun a => if a = alice then some mallory else some a) none'
      (sealed bob 1 (chatSig mallory (encodeEnv env))))) (some 4)
  checkEq "signed, not an envelope: check 2"
    (refusedBy (recv bob some none' (sealed bob 1 (chatSig alice (.text 1))))) (some 2)
  checkEq "signed outside chat (tag other 0): check 3"
    (refusedBy (recv bob some none' (sealed bob 1 (.sign alice ⦃.tag (.other 0), encodeEnv env⦄))))
    (some 3)
  checkEq "replay (number 0 already delivered from Alice): check 6"
    (refusedBy (recv bob some (fun a => if a = alice then 1 else 0) msg)) (some 6)
  checkEq "replay, counters read from a trace: check 6"
    (refusedBy (recv bob some (nextIn honestTrace bob) msg)) (some 6)
  checkEq "early (number 1 before number 0): check 6, reported as early"
    (match recv bob some none' (sealed bob 2 (chatSig alice (encodeEnv ⟨alice, bob, 2, 1, 0, 3⟩))) with
     | .error (.early 0 1) => true | _ => false) true
  checkEq "Alice's next number after the honest trace is accepted"
    (accepted (recv bob some (nextIn honestTrace bob) (sealed bob 2 (chatSig alice
      (encodeEnv ⟨alice, bob, 2, 1, 0, 3⟩))))) (some ⟨alice, bob, 2, 1, 0, 3⟩)
  -- Check 7 (Stage 36): the receiver's window.
  checkEq "signed more than maxAge before the receiver's clock: check 7 (stale)"
    (Core.receive Symbolic bob some (window (maxAge + 1)) none' msg matches .error .stale) true
  checkEq "exactly maxAge before: accepted" (accepted (Core.receive Symbolic bob some (window maxAge) none' msg))
    (some env)
  checkEq "signed after the receiver's clock, beyond the skew: check 7 (from the future)"
    (Core.receive Symbolic bob some (window 0) none'
      (sealed bob 1 (chatSig alice (encodeEnv ⟨alice, bob, 1, 0, maxSkew + 1, 1⟩))) matches .error .fromTheFuture)
    true
  checkEq "a stale message ahead of the expected number: refused, not early (check 7 comes first)"
    (refusedBy (Core.receive Symbolic bob some (window (maxAge + 1)) none'
      (sealed bob 2 (chatSig alice (encodeEnv ⟨alice, bob, 2, 5, 0, 2⟩))))) (some 7)
  -- A skip (Stage 32) moves the number expected forward.
  let afterSkip := nextIn [.skipped bob alice 1] bob
  checkEq "after skipping number 0: Alice's number 1 is accepted"
    (accepted (recv bob some afterSkip (sealed bob 3 (chatSig alice (encodeEnv ⟨alice, bob, 3, 1, 0, 4⟩)))))
    (some ⟨alice, bob, 3, 1, 0, 4⟩)
  checkEq "and number 0, arriving late, is refused: check 6" (refusedBy (recv bob some afterSkip msg)) (some 6)
  -- Ordering (Stage 33): without check 6, Alice's second message is accepted before her first; the
  -- real receive finds it early.
  checkEq "without check 6, Alice's second message is accepted first"
    (accepted (Attacks.receiveNoCheck6 bob some (window 0) (nextIn Attacks.ordSent bob) Attacks.ordMsg1))
    (some ⟨alice, bob, 2, 1, 0, 2⟩)
  checkEq "the real receive: early (6)"
    (refusedBy (recv bob some (nextIn Attacks.ordSent bob) Attacks.ordMsg1)) (some 6)
  checkEq "what Alice sent Bob, in order" (sentSeq Attacks.ordSent alice bob) [(1, 0, 0, 1), (2, 1, 0, 2)]
  checkEq "the reordering: delivered in the wrong order"
    (deliveredSeq Attacks.reorderTrace bob alice) [(2, 1, 0, 2), (1, 0, 0, 1)]
  -- The weakened receivers accept what the real one refuses.
  checkEq "without check 5, the forwarded message is accepted"
    (match Attacks.receiveNoCheck5 Symbolic carol some (window 0) none' Attacks.fwdMsg with
     | .ok e => some e | .error _ => none) (some Attacks.fwdEnv)
  checkEq "without check 3, the signature made outside chat is accepted"
    (match Attacks.receiveNoCheck3 Symbolic bob some (window 0) none' Attacks.ccMsg with
     | .ok e => some e | .error _ => none) (some Attacks.ccEnv)
  let seen1 := nextIn [.delivered bob alice 1 0 0 1 0] bob
  checkEq "without check 6, a delivered message is accepted again"
    (accepted (Attacks.receiveNoCheck6 bob some (window 0) seen1 Attacks.rpMsg)) (some env)
  checkEq "the real receive refuses it: check 6"
    (refusedBy (recv bob some seen1 Attacks.rpMsg)) (some 6)
  -- The honest trace, printed.
  let shown := toString honestTrace
  check "the honest trace prints in paper notation"
    ((shown.splitOn "crypt (pubEK (user 2)) (key (sess 1))").length > 1 &&
     (shown.splitOn "delivered (user 2) (user 1) id 1").length > 1) shown

end LeanChat.Test.Model.Symbolic
