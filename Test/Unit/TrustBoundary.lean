import Audit.TrustBoundary
import Test.Framework
-- Imported so that the fixture's .olean files are built before the test runs.
import Test.Fixtures.TrustViolations
import Test.Fixtures.References
import Test.Fixtures.SigningRefs
import Audit.References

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

/-- The reference rules (`Audit.References`, Stage 46): on a fixture, the rule finds exactly the
    constants that print around the allowed namespace; on `LeanChat`, no rule is broken. -/
def referencesSuite : Suite := .mk "reference-rules" do
  let fixtureEnv ← Audit.load { root := `Test.Fixtures.References }
  let rule : Audit.ReferenceRule :=
    { name := "fixture prints only through Out", scope := `Test.Fixtures.References,
      forbidden := Audit.printing, allowed := [`RefFixture.Out] }
  let v := rule.check fixtureEnv
  -- `badLoop` is a `partial def`: its body is `badLoop._unsafe_rec`; `badLocal`'s is `badLocal.go`.
  checkEq "fixture: the constants that print directly"
    (sorted (v.map (·.decl)))
    (sorted #[`RefFixture.badPrint, `RefFixture.badStream, `RefFixture.badLoop._unsafe_rec,
              `RefFixture.badLocal.go])
  check "fixture: the allowed namespace and its callers are accepted"
    (!v.any fun x => (`RefFixture.Out).isPrefixOf x.decl || x.decl == `RefFixture.good ||
      x.decl == `RefFixture.goodAll)
  -- The signing and randomness rules (Stage 48), each scoped to a fixture that breaks it.
  let signEnv ← Audit.load { root := `Test.Fixtures.SigningRefs }
  let inFixture (n : Nat) : Array Name :=
    match Audit.leanChatRules[n]? with
    | some r => ({ r with scope := `Test.Fixtures.SigningRefs } : Audit.ReferenceRule).check signEnv |>.map (·.decl)
    | none => #[]
  checkEq "fixture: the chat-tag rule finds tagging around the guard (directly and through the scheme)"
    (sorted (inFixture 1)) (sorted #[`SigningFixture.badTag, `SigningFixture.badScheme])
  checkEq "fixture: the rotation-tag rule finds a notice signed outside rotateTo"
    (sorted (inFixture 2)) (sorted #[`SigningFixture.badRotation])
  checkEq "fixture: the randomness rule finds IO.getRandomBytes and IO.rand"
    (sorted (inFixture 3)) (sorted #[`SigningFixture.badId, `SigningFixture.badRand])
  let env ← Audit.load { root := `LeanChat }
  let refs := Audit.checkReferences env Audit.leanChatRules
  checkEq "LeanChat: no reference rule is broken" (refs.map (·.decl.toString)) #[]
  checkEq "LeanChat: four rules" Audit.leanChatRules.length 4
  -- The chat-tag rule sees the protocol: `Concrete.scheme` mentions `SecretKey.signMessage`.
  check "LeanChat: the chat-tag rule sees Concrete.scheme sign"
    ((env.find? `LeanChat.Protocol.Concrete.scheme).any fun ci =>
      (Audit.mentioned ci).contains `LeanChat.OpenPGP.SecretKey.signMessage)
  -- The rule sees the client: `Client.Out.emit` mentions `IO.println`, and is allowed.
  let emit := env.find? `LeanChat.Client.Out.emit
  check "LeanChat: the rule sees Client.Out.emit print"
    (emit.any fun ci => (Audit.mentioned ci).contains ``IO.println)

end LeanChat.Test.Unit.TrustBoundary
