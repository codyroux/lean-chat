import Test.Fixtures.Witnesses.Trust

/-!
Fixture for the witness rule (`Audit.Witnesses`, Stage 53): the theorem module of the fixture library.
Violations: `usesMissing` takes an assumption no witness covers; `bad_witness`, registered as a
witness, takes a stated assumption (and, as a theorem here, takes it uncovered). Accepted: a theorem
taking a covered assumption, one taking an exempt one, and a witness taking an exempt one.
-/

namespace WFixture

theorem usesHolds (_h : Holds 0) : True := trivial

theorem usesMissing (_h : Missing) : True := trivial

theorem usesPrim (_h : Contracts.Prim) : True := trivial

theorem holds_witness (_h : Contracts.Prim) : ∃ n, Holds n := ⟨0, rfl⟩

theorem bad_witness (h : Missing) : Missing := h

end WFixture
