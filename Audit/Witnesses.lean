import Audit.TrustBoundary

/-!
# Witness rule (Stage 53, D35): every assumption a theorem takes can hold

`trust-report` checks that assumptions are explicit hypotheses, never axioms. Red-team round 2 (S1)
showed that this is not enough: a hypothesis that can never hold makes every theorem that takes it
vacuous, and `ReadDerivable` was such a hypothesis for 14 stages. This rule makes the next one a build
failure.

A **witness** is a theorem that shows assumptions can hold: its conclusion states them (for instance
`∃ w evs, Exec w evs ∧ Assumptions w evs ∧ …`), and its hypotheses take no stated assumption except
exempt ones. The rule:
* every registered witness exists, is a theorem, and takes no stated assumption, except those under
  an exempt prefix;
* every stated assumption that a theorem of the theorem module takes (in its statement) occurs in the
  conclusion of some registered witness, unless it is exempt.

The exempt assumptions are the primitive contracts (`LeanChat.Trust.Contracts`): they are statements
about foreign functions, which Lean cannot evaluate, so no Lean proof can show they hold; test vectors
check them. The check is syntactic: it looks for the assumption's constant in the witness's
conclusion, so a witness must state the assumptions it covers positively (`noForgery_excludes_forgery`
mentions `NoForgery` under a negation and is not registered).

The rule for `LeanChat` is `leanChatWitnesses`; the test suite checks that it finds the violations
of a fixture that breaks it (`Test/Fixtures/Witnesses.lean`).
-/

open Lean

namespace Audit

structure WitnessRule where
  /-- Assumptions under these prefixes need no witness, and witnesses may take them. -/
  exempt : List Name
  /-- The registered witness theorems. -/
  witnesses : List Name

def WitnessRule.isExempt (rule : WitnessRule) (n : Name) : Bool := rule.exempt.any (·.isPrefixOf n)

/-- A statement's hypotheses (the types of its leading binders) and its conclusion. -/
def splitStatement : Expr → Array Expr × Expr
  | .forallE _ d b _ => let (hs, c) := splitStatement b; (#[d] ++ hs, c)
  | .mdata _ e => splitStatement e
  | e => (#[], e)

/-- The witnesses of `LeanChat`. -/
def leanChatWitnesses : WitnessRule where
  exempt := [`LeanChat.Trust.Contracts]
  witnesses := [`LeanChat.Security.assumptions_satisfiable, `LeanChat.Security.localStateIntegrity_initial,
    `LeanChat.Security.sendStateIntegrity_initial, `LeanChat.Security.contactsIntegrity_initial]

/-- The result of the witness rule: violations, and the assumptions each witness covers. -/
structure WitnessResult where
  violations : Array Violation
  covered : Array (Name × Array Name)

/-- Check the witness rule for the stated assumptions of `r`. -/
def checkWitnesses (cfg : Config) (env : Environment) (r : Result) (rule : WitnessRule) :
    WitnessResult := Id.run do
  let stated := r.assumptions.map (·.decl)
  let mut covered : Array (Name × Array Name) := #[]
  let mut vs : Array Violation := #[]
  for w in rule.witnesses do
    let mod := (moduleOf? env w).getD .anonymous
    match env.find? w with
    | some (.thmInfo ti) =>
      let (hyps, concl) := splitStatement ti.type
      let hypUsed := hyps.foldl (fun acc h => acc ++ h.getUsedConstants) #[]
      let taken := stated.filter fun a => hypUsed.contains a && !rule.isExempt a
      for a in taken do
        vs := vs.push { decl := w, module := mod, reason := s!"a witness takes the assumption {a}" }
      if taken.isEmpty then
        covered := covered.push (w, stated.filter (concl.getUsedConstants.contains ·))
    | _ => vs := vs.push { decl := w, module := mod, reason := "the registered witness is not a theorem" }
  let all := covered.foldl (fun acc (_, cs) => acc ++ cs) #[]
  let consts := env.constants.map₁.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  for (n, ci) in consts do
    unless ci matches .thmInfo _ && !n.isInternal && moduleOf? env n == some cfg.theoremModule do continue
    let used := ci.type.getUsedConstants
    for a in stated do
      if used.contains a && !rule.isExempt a && !all.contains a then
        vs := vs.push { decl := n, module := cfg.theoremModule,
                        reason := s!"takes {a}, which no registered witness shows can hold" }
  return { violations := vs, covered }

/-- Human-readable lines. -/
def WitnessResult.render (rule : WitnessRule) (r : WitnessResult) : List String := Id.run do
  let mut out := [s!"Witnesses ({rule.witnesses.length}; every assumption a theorem takes can hold, except {rule.exempt}):"]
  for (w, cs) in r.covered do
    out := out ++ [s!"  {w}", s!"      shows: {", ".intercalate (cs.toList.map toString)}"]
  if r.violations.isEmpty then
    out := out ++ ["Witness rule: OK"]
  else
    out := out ++ [s!"Witness rule violations ({r.violations.size}):"]
    for v in r.violations do
      out := out ++ [s!"  {v.decl}  [{v.module}]: {v.reason}"]
  return out

end Audit
