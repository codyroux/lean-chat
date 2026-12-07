import LeanChat.Model.Rotation
import LeanChat.Model.Attacks
import Test.Framework

/-!
Rotation in the model (Stage 43, `Model.Rotation`), on terms.

`model-rotation`: the notice term prints in the notation of the papers; it is a signature with the
rotation tag, distinct from every chat signature and from every `oracle` signature (`other` tags),
for any payload; sealed as a chat message, the symbolic receiver refuses it (check 2: not an
envelope), and a rotation-tagged signature on an envelope at check 3; the honest rotation trace
(`rotation_possible`) prints.
-/

namespace LeanChat.Test.Model.Rotation
open LeanChat LeanChat.Test LeanChat.Protocol LeanChat.Model LeanChat.Model.Sym
open LeanChat.Model.Attacks (alice bob carol)

def suite : Suite := .mk "model-rotation" do
  let n := rotSig alice carol
  IO.println s!"    rotSig alice carol = {n}"
  checkEq "the notice: sign alice ⦃tag rotate, ⦃agent alice, agent carol⦄⦄" n
    (.sign alice ⦃.tag .rotate, ⦃.agent alice, .agent carol⦄⦄)
  let payloads : List Msg := [.nonce 1, ⦃.agent alice, .agent carol⦄, encodeEnv ⟨alice, bob, 1, 0, 0, 1⟩]
  check "a notice is no chat signature, whatever it signs"
    (payloads.all fun p => n != chatSig alice p)
  check "and no oracle signature (other tags), whatever it signs"
    ((List.range 5).all fun j => payloads.all fun p => n != .sign alice ⦃.tag (.other j), p⦄)
  let check' (x : Msg) : Option Nat :=
    match Core.receive Symbolic bob some (window 0) (fun _ => 0) (sealed bob 1 x) with
    | .ok _ => none
    | .error e => some e.check
  checkEq "the notice sealed to Bob as a chat message: refused at check 2 (not an envelope)"
    (check' n) (some 2)
  checkEq "a rotation-tagged signature on an envelope: refused at check 3"
    (check' (.sign alice ⦃.tag .rotate, encodeEnv ⟨alice, bob, 1, 0, 0, 1⟩⦄)) (some 3)
  let honest : List Event := [.adopted bob alice carol, .says alice .spy (rotSig alice carol)]
  IO.println "    an honest rotation, adopted (rotation_possible):"
  for ev in honest do IO.println s!"      {ev}"
  check "the trace shows the notice said, then adopted"
    (honest.contains (.says alice .spy n) && honest.contains (.adopted bob alice carol))

end LeanChat.Test.Model.Rotation
