import Audit.TrustBoundary
import Test.Framework
-- Imported so that the fixture's .olean files are built before the test runs.
import Test.Fixtures.TrustViolations

/-!
Tests for the trust-boundary audit (`Audit.TrustBoundary`):
* on a fixture with deliberate violations, it reports exactly those;
* on the real `LeanChat` library, it reports none (so `lake test` enforces the rules too).
-/

namespace LeanChat.Test.Unit.TrustBoundary
open LeanChat.Test Lean

def sorted (xs : Array Name) : List Name :=
  (xs.qsort Name.quickLt).toList.eraseDups

def suite : Suite := .mk "trust-boundary" do
  -- Fixture: deliberate violations.
  let cfg : Audit.Config := { root := `Test.Fixtures.TrustViolations }
  let r := Audit.scan cfg (← Audit.load cfg)
  checkEq "fixture: violating declarations"
    (sorted (r.violations.map (·.decl)))
    (sorted #[`Fixture.strayImpl, `Fixture.strayOpaque, `Fixture.strayAxiom,
              `Fixture.usesAxiom, `Fixture.usesSorry])
  checkEq "fixture: trusted declarations found"
    (sorted (r.findings.map (·.decl)))
    (sorted #[`Fixture.allowedImpl, `Fixture.allowedOpaque,
              `Fixture.strayImpl, `Fixture.strayOpaque, `Fixture.strayAxiom])
  checkEq "fixture: stated assumptions" (sorted (r.assumptions.map (·.decl))) [`Fixture.AllowedAssumption]
  check "fixture: sorry is named as such"
    (r.violations.any fun v => v.decl == `Fixture.usesSorry && v.reason == "uses `sorry`")
  -- The real library.
  let cfg : Audit.Config := { root := `LeanChat }
  let r := Audit.scan cfg (← Audit.load cfg)
  check "LeanChat: modules were audited" (r.modules.size > 0)
  checkEq "LeanChat: no violations" (r.violations.map (·.decl.toString)) #[]
  check "LeanChat: contracts are listed as assumptions"
    (r.assumptions.any (·.decl == `LeanChat.Trust.Contracts.Primitives))

end LeanChat.Test.Unit.TrustBoundary
