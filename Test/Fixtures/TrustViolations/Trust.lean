/-!
Fixture for `Test/Unit/TrustBoundary.lean`: the *trusted* module of the fixture library.
Trust-boundary declarations here are allowed and must be reported as findings, not violations.

(No `@[extern]` here: the test executable links this module, and a missing C symbol would break linking.)
-/

namespace Fixture

def fastImpl (n : Nat) : Nat := n

@[implemented_by fastImpl]
def allowedImpl (n : Nat) : Nat := n

opaque allowedOpaque : Nat

/-- A stated assumption: listed by the audit, not a violation. -/
def AllowedAssumption : Prop := allowedOpaque = allowedOpaque

/-- A predicate (not a closed Prop): not listed as an assumption. -/
def NotAnAssumption (n : Nat) : Prop := n = allowedOpaque

end Fixture
