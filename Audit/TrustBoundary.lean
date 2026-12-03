import Lean

/-!
# Trust-boundary audit

Checks the rules of `docs/PLAN.md` §6.4 on a compiled library:

1. Every `@[extern]`, `@[implemented_by]` and `opaque` declaration lives under the library's trust
   prefix (`LeanChat.Trust` for the real library). Implementation links that Lean generates itself
   (`partial def`, `ctorIdx`) are not counted.
2. No `axiom` declarations at all — assumptions are hypotheses, never axioms.
3. Every declaration depends only on the standard axioms `propext`, `Classical.choice`, `Quot.sound`
   (so no `sorry`, no `native_decide`, no project axioms).

It also lists the *stated assumptions*: closed `Prop`s defined under the trust prefix (contracts,
environment assumptions). They are not violations. They are the hypotheses that theorems may take, and
the report shows them so that the whole trusted base appears in one place.

Used by the `trust-report` executable and by the test suite (`Test/Unit/TrustBoundary.lean`), which
runs it against a fixture full of deliberate violations.
-/

open Lean

namespace Audit

/-- Which library to audit. -/
structure Config where
  /-- Root module; all modules with this prefix are audited. -/
  root : Name
  /-- Modules with this prefix may contain trust-boundary declarations. -/
  trustPrefix : Name := root ++ `Trust

/-- The only axioms proofs may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Category of a declaration that crosses the trust boundary. -/
inductive Kind where
  | extern
  | implementedBy (target : Name)
  | opaque
  | axiom
  deriving BEq, Repr

def Kind.describe : Kind → String
  | .extern => "@[extern]"
  | .implementedBy t => s!"@[implemented_by {t}]"
  | .opaque => "opaque"
  | .axiom => "axiom"

/-- A trust-boundary declaration found in an audited module. -/
structure Finding where
  decl : Name
  module : Name
  kind : Kind

/-- A rule violation. -/
structure Violation where
  decl : Name
  module : Name
  reason : String

/-- A stated assumption: a closed `Prop` defined under the trust prefix. -/
structure Assumption where
  decl : Name
  module : Name

/-- Result of an audit. -/
structure Result where
  modules : Array Name
  findings : Array Finding
  violations : Array Violation
  assumptions : Array Assumption

/-- Minimal monad giving `collectAxioms` read access to an environment. -/
abbrev EnvM := ReaderT Environment Id

instance : MonadEnv EnvM where
  getEnv := read
  modifyEnv _ := pure ()

/-- Module defining `n`, if it was imported. -/
def moduleOf? (env : Environment) (n : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? n
  env.header.moduleNames[idx.toNat]?

/--
`@[implemented_by]` links that Lean itself generates, which are not trust-boundary crossings:
every inductive `T` gets `T.ctorIdx` implemented by `T.ctorIdx._impl`.
Kept deliberately narrow: anything else must live under the trust prefix.
-/
def isGeneratedImplementation (n t : Name) : Bool :=
  t == n ++ `_unsafe_rec ||
  (n matches .str _ "ctorIdx" && t == n ++ `_impl)

/--
`partial def f` is elaborated to `opaque f` plus a companion `f._unsafe_rec` holding the real code
(Lean 4.36; no `implemented_by` attribute is involved). Such an opaque is not a trust-boundary
crossing: it states nothing about `f` beyond its type being inhabited. We require the companion to
come from the same module, so it cannot be supplied from elsewhere.
-/
def isPartialDef (env : Environment) (n : Name) : Bool :=
  let c := n ++ `_unsafe_rec
  env.contains c && moduleOf? env c == moduleOf? env n

/-- Classify a constant as a trust-boundary declaration, if it is one. -/
def classify (env : Environment) (n : Name) (ci : ConstantInfo) : Option Kind :=
  if isExtern env n then some .extern
  else match Compiler.getImplementedBy? env n with
    | some t => if isGeneratedImplementation n t then none else some (.implementedBy t)
    | none =>
      match ci with
      | .axiomInfo _ => some .axiom
      | .opaqueInfo _ => if isPartialDef env n then none else some .opaque
      | _ => none

/-- Audit every constant defined in a module under `cfg.root`. -/
def scan (cfg : Config) (env : Environment) : Result := Id.run do
  let mut findings := #[]
  let mut violations := #[]
  let mut assumptions := #[]
  let consts := env.constants.map₁.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  for (n, ci) in consts do
    let some mod := moduleOf? env n | continue
    unless cfg.root.isPrefixOf mod do continue
    if ci.isUnsafe then continue
    -- Stated assumptions: closed Props (definitions or structures) in trust modules.
    if cfg.trustPrefix.isPrefixOf mod && ci.type == .sort .zero &&
        (ci matches .defnInfo _ || ci matches .inductInfo _) then
      assumptions := assumptions.push { decl := n, module := mod }
    -- Rules 1 and 2: trust-boundary declarations.
    if let some k := classify env n ci then
      findings := findings.push { decl := n, module := mod, kind := k }
      if k == .axiom then
        violations := violations.push
          { decl := n, module := mod, reason := "`axiom` is forbidden; state assumptions as hypotheses" }
      else if !cfg.trustPrefix.isPrefixOf mod then
        violations := violations.push
          { decl := n, module := mod, reason := s!"{k.describe} outside {cfg.trustPrefix}" }
    -- Rule 3: dependence on non-standard axioms (sorry, native_decide, project axioms, ...).
    let axs := (collectAxioms n : EnvM (Array Name)).run env
    let bad := axs.filter (!standardAxioms.contains ·)
    unless bad.isEmpty do
      let what := if bad.contains ``sorryAx then "uses `sorry`" else s!"depends on axioms {bad.toList}"
      violations := violations.push { decl := n, module := mod, reason := what }
  let modules := env.header.moduleNames.filter (cfg.root.isPrefixOf ·)
  return { modules, findings, violations, assumptions }

/-- Load the compiled library `cfg.root` (its `.olean` files must be built and on the search path). -/
def load (cfg : Config) : IO Environment := do
  initSearchPath (← findSysroot)
  importModules #[{ module := cfg.root }] {} (trustLevel := 1024)

/-- First line of a declaration's docstring, if any. -/
def docSummary (env : Environment) (n : Name) : IO String := do
  match ← findDocString? env n with
  | some d => return ((d.trimAscii.toString.splitOn "\n").headD "").trimAscii.toString
  | none => return ""

/-- Human-readable report. -/
def Result.render (env : Environment) (cfg : Config) (r : Result) : IO String := do
  let mut out := #[s!"trust-report: audited {r.modules.size} modules under {cfg.root}", "",
    s!"Trusted declarations ({r.findings.size}):"]
  if r.findings.isEmpty then out := out.push "  (none)"
  for f in r.findings do
    out := out.push s!"  {f.kind.describe}  {f.decl}  [{f.module}]"
  out := out.push ""
  out := out.push s!"Stated assumptions ({r.assumptions.size}; used only as explicit hypotheses):"
  if r.assumptions.isEmpty then out := out.push "  (none)"
  for a in r.assumptions do
    let doc ← docSummary env a.decl
    let docLine := if doc.isEmpty then "" else s!"\n      {doc}"
    out := out.push (s!"  {a.decl}  [{a.module}]" ++ docLine)
  out := out.push ""
  if r.violations.isEmpty then
    out := out.push "Violations: none"
    out := out.push s!"OK: all declarations use only the axioms {standardAxioms}"
  else
    out := out.push s!"Violations ({r.violations.size}):"
    for v in r.violations do
      out := out.push s!"  {v.decl}  [{v.module}]: {v.reason}"
  return "\n".intercalate out.toList

end Audit
