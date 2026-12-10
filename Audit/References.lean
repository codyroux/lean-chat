import Audit.TrustBoundary

/-!
# Reference rules (Stage 46)

Some properties of the code are of the form "all of X goes through Y": everything the client
prints goes through `Client.Out`, which is proved to keep text from outside lean-chat from passing
for a message (red-team F1). A proof about `Y` says nothing about code that goes around it. A
**reference rule** closes that gap mechanically: in the modules of its scope, no constant may
mention one of the rule's forbidden constants, unless the constant's name is under one of the rule's
allowed prefixes.

"Mention" is direct: a constant whose type or value (definitions, opaques, and the `_unsafe_rec`
bodies of `partial def`s) contains the forbidden constant. Auxiliary constants Lean makes for a
definition (`match_1`, `go`, `_unsafe_rec`, …) are named under it, so they are allowed or not with
it. Calling an allowed function that prints is fine: that is the point. Theorems are not checked: a
proof never runs, and the proofs about `Y` must mention it.

Stage 48 adds the signing rules (red-team F3, D28): only the protocol tags. The chat tag is made by
`SecretKey.signMessage`, called only by `Concrete.scheme` (whose `sign` only `Core.compose` calls,
on an envelope it encoded) and by the guarded developer signing `Protocol.devSignTagged`; the
rotation tag by `signRotation`, called only by `rotateTo`. And the randomness rule (F7a): nothing
calls `IO.getRandomBytes` or `IO.rand`; randomness comes from `Crypto.Random`.

The rules for `LeanChat` are `leanChatRules`; `trust-report` checks them, and the test suite checks
that each rule finds the violations of a fixture that breaks it (`Test/Fixtures/References.lean`).
-/

open Lean

namespace Audit

structure ReferenceRule where
  /-- What the rule is for, for the report. -/
  name : String
  /-- Constants defined in modules with this prefix are checked. -/
  scope : Name
  /-- What they may not mention. -/
  forbidden : List Name
  /-- Constants under these prefixes may mention them. -/
  allowed : List Name

/-- The constants a constant's type and value mention. -/
def mentioned (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]

/-- The violations of a rule in an environment: each constant in scope, not allowed, that mentions
    a forbidden constant. -/
def ReferenceRule.check (env : Environment) (r : ReferenceRule) : Array Violation := Id.run do
  let mut out := #[]
  let consts := env.constants.map₁.toArray.qsort (fun a b => a.1.toString < b.1.toString)
  for (n, ci) in consts do
    if ci matches .thmInfo _ then continue
    let some mod := moduleOf? env n | continue
    unless r.scope.isPrefixOf mod do continue
    if r.allowed.any (·.isPrefixOf n) then continue
    let used := mentioned ci
    let bad := r.forbidden.filter used.contains
    unless bad.isEmpty do
      out := out.push { decl := n, module := mod,
                        reason := s!"{r.name}: mentions {bad} (allowed only under {r.allowed})" }
  return out

/-- The printing primitives of Lean's `IO`. -/
def printing : List Name :=
  [``IO.println, ``IO.eprintln, ``IO.print, ``IO.eprint, ``IO.getStdout, ``IO.getStderr]

/-- What signs with the chat tag. -/
def chatTagging : List Name :=
  [`LeanChat.OpenPGP.signMessage, `LeanChat.OpenPGP.SecretKey.signMessage, `LeanChat.OpenPGP.sealMessage,
   `LeanChat.Protocol.Scheme.sign]

/-- Randomness Lean does not promise is cryptographic. -/
def weakRandomness : List Name := [``IO.getRandomBytes, ``IO.rand]

/-- The reference rules of `LeanChat`. -/
def leanChatRules : List ReferenceRule := [
  { name := "the client prints only through Client.Out (Stage 46, F1)"
    scope := `LeanChat.Client
    forbidden := printing
    allowed := [`LeanChat.Client.Out] },
  { name := "only the protocol signs with the chat tag (Stage 48, F3)"
    scope := `LeanChat
    forbidden := chatTagging
    allowed := [`LeanChat.OpenPGP.SecretKey.signMessage, `LeanChat.OpenPGP.sealMessage,
                `LeanChat.Protocol.Concrete.scheme, `LeanChat.Protocol.Core.compose,
                `LeanChat.Protocol.devSignTagged,
                -- a proposition about `sign` (the correctness of a scheme): it never runs
                `LeanChat.Protocol.Scheme.Correct] },
  { name := "only rotateTo signs with the rotation tag (Stage 48, F3)"
    scope := `LeanChat
    forbidden := [`LeanChat.Protocol.signRotation]
    allowed := [`LeanChat.OpenPGP.SecretKeyBlock.rotateTo] },
  { name := "randomness only from Crypto.Random (Stage 48, F7a)"
    scope := `LeanChat
    forbidden := weakRandomness
    allowed := [] }]

/-- Check every rule. -/
def checkReferences (env : Environment) (rules : List ReferenceRule) : Array Violation :=
  rules.foldl (fun acc r => acc ++ r.check env) #[]

/-- The rules, for the report. -/
def renderRules (rules : List ReferenceRule) (violations : Array Violation) : List String :=
  s!"Reference rules ({rules.length}):" :: rules.map fun r =>
    let n := (violations.filter (·.reason.startsWith r.name)).size
    s!"  {r.name}: {if n == 0 then "OK" else s!"{n} violation(s)"}"

end Audit
