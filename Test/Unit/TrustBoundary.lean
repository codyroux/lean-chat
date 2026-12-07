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
  checkEq "fixture: stated assumptions" (sorted (r.assumptions.map (·.decl)))
    (sorted #[`Fixture.AllowedAssumption, `Fixture.ParamAssumption, `Fixture.BundledAssumption])
  check "fixture: sorry is named as such"
    (r.violations.any fun v => v.decl == `Fixture.usesSorry && v.reason == "uses `sorry`")
  -- The real library.
  let cfg : Audit.Config := { root := `LeanChat }
  let r := Audit.scan cfg (← Audit.load cfg)
  check "LeanChat: modules were audited" (r.modules.size > 0)
  checkEq "LeanChat: no violations" (r.violations.map (·.decl.toString)) #[]
  check "LeanChat: contracts are listed as assumptions"
    (r.assumptions.any (·.decl == `LeanChat.Trust.Contracts.Primitives))
  let expected := [`LeanChat.Trust.DolevYao.ReadDerivable, `LeanChat.Trust.DolevYao.RotationDerivable,
    `LeanChat.Trust.Environment.keyBinding,
    `LeanChat.Trust.Environment.localSecrecy, `LeanChat.Trust.Environment.rngFresh,
    `LeanChat.Trust.Environment.signatureDomain, `LeanChat.Trust.Environment.localStateIntegrity,
    `LeanChat.Trust.Assumptions]
  checkEq "LeanChat: the environment and Dolev–Yao assumptions are listed"
    (expected.filter fun n => !r.assumptions.any (·.decl == n)) []
  check "LeanChat: DolevYaoSound is proved (Stage 39), not an assumption"
    (!r.assumptions.any fun a => a.decl.components.getLast!.toString == "DolevYaoSound")
  -- docs/ASSUMPTIONS.md names every listed assumption (by its last component, in backticks).
  let doc ← IO.FS.readFile "docs/ASSUMPTIONS.md"
  let missing := r.assumptions.toList.filterMap fun a =>
    let short := a.decl.components.getLast!.toString
    if (doc.splitOn s!"`{short}`").length > 1 then none else some a.decl
  checkEq "docs/ASSUMPTIONS.md names every stated assumption" missing []

end LeanChat.Test.Unit.TrustBoundary
