/-!
Fixture for the witness rule (`Audit.Witnesses`, Stage 53): the stated assumptions of the fixture
library.
-/

namespace WFixture

/-- An assumption a witness shows can hold. -/
def Holds (n : Nat) : Prop := n = n

/-- An assumption no witness covers. -/
def Missing : Prop := 1 = 1

/-- An exempt assumption (a "contract"). -/
def Contracts.Prim : Prop := True

end WFixture
