import Audit.TrustBoundary
import Audit.References
-- Imported only so that `lake exe trust-report` builds the library before auditing it.
import LeanChat

/-!
# `trust-report` — audit of the `LeanChat` trust boundary

Prints every trusted declaration (externs, `implemented_by`, opaques) and every violation of the rules
in `Audit.TrustBoundary`, then checks the reference rules of `Audit.References` (Stage 46). Exits with
code 1 if there are violations, so CI fails.
-/

def main : IO UInt32 := do
  let cfg : Audit.Config := { root := `LeanChat }
  let env ← Audit.load cfg
  let result := Audit.scan cfg env
  IO.println (← result.render env cfg)
  let refs := Audit.checkReferences env Audit.leanChatRules
  IO.println ""
  for l in Audit.renderRules Audit.leanChatRules refs do IO.println l
  for v in refs do IO.println s!"  {v.decl}  [{v.module}]: {v.reason}"
  return if result.violations.isEmpty && refs.isEmpty then 0 else 1
