import Test.Fixtures.TrustViolations.Trust

/-!
Fixture for `Test/Unit/TrustBoundary.lean`: deliberate violations of the trust rules, plus
declarations that look similar but must be accepted. The test checks the audit reports exactly these.
-/

namespace Fixture

-- Violations -----------------------------------------------------------------------------------

@[implemented_by fastImpl]
def strayImpl (n : Nat) : Nat := n

opaque strayOpaque : Nat

axiom strayAxiom : 1 = 1

theorem usesAxiom : 1 = 1 := strayAxiom

set_option warn.sorry false in
theorem usesSorry : 2 = 2 := sorry

-- Accepted -------------------------------------------------------------------------------------

partial def loop (n : Nat) : Nat := loop n

inductive Color where
  | red
  | green

theorem fine : 1 + 1 = 2 := rfl

theorem usesClassical (p : Prop) : p ∨ ¬p := Classical.em p

end Fixture
