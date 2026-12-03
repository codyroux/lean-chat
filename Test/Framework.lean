/-!
# A tiny test framework

Tests are grouped into `Suite`s. A suite body runs in `TestM`, which records the outcome of each
check; an exception escaping a suite is recorded as a failure of that suite rather than aborting the run.

```lean
def suite : Suite := .mk "base64" do
  checkEq "empty" (encode "") ""
  check "roundtrip" (decode (encode b) == some b)
```
-/

namespace LeanChat.Test

/-- Outcome of a single check. -/
structure Outcome where
  name : String
  ok : Bool
  detail : String := ""

/-- Monad for test bodies: IO plus the list of outcomes so far. -/
abbrev TestM := StateT (Array Outcome) IO

/-- A named group of checks. -/
structure Suite where
  name : String
  body : TestM Unit

/-- Record a boolean check. -/
def check (name : String) (cond : Bool) (detail : String := "") : TestM Unit :=
  modify (·.push { name, ok := cond, detail := if cond then "" else detail })

/-- Record an equality check, showing both values on failure. -/
def checkEq {α : Type} [BEq α] [Repr α] (name : String) (actual expected : α) : TestM Unit :=
  check name (actual == expected)
    s!"expected {reprStr expected}\n      got      {reprStr actual}"

/-- Record that an IO action throws. -/
def checkThrows {α : Type} (name : String) (act : IO α) : TestM Unit := do
  let threw ← try discard act; pure false catch _ => pure true
  check name threw "expected an exception, but none was thrown"

/-- Totals of a run. -/
structure Summary where
  passed : Nat := 0
  failed : Nat := 0

/-- Run one suite, print its results, and add them to the summary. -/
def runSuite (s : Suite) (sum : Summary) : IO Summary := do
  let outcomes ← try
      (·.2) <$> s.body.run #[]
    catch e =>
      pure #[{ name := "<suite aborted>", ok := false, detail := s!"uncaught exception: {e}" }]
  let failed := outcomes.filter (!·.ok)
  let passed := outcomes.size - failed.size
  let mark := if failed.isEmpty then "PASS" else "FAIL"
  IO.println s!"[{mark}] {s.name}: {passed}/{outcomes.size}"
  for o in failed do
    IO.println s!"    ✗ {o.name}"
    unless o.detail.isEmpty do IO.println s!"      {o.detail}"
  return { passed := sum.passed + passed, failed := sum.failed + failed.size }

/--
Run the suites whose name contains one of `filters` (all suites if `filters` is empty).
Returns the process exit code: 0 iff every check passed.
-/
def runAll (suites : List Suite) (filters : List String) : IO UInt32 := do
  let selected := if filters.isEmpty then suites
    else suites.filter fun s => filters.any fun f => (s.name.splitOn f).length > 1
  let mut sum : Summary := {}
  for s in selected do
    sum ← runSuite s sum
  IO.println ""
  IO.println s!"{selected.length} suites, {sum.passed + sum.failed} checks, {sum.failed} failures"
  return if sum.failed == 0 then 0 else 1

end LeanChat.Test
