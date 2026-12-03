/-!
# Version information

Single source of truth for the application version. Keep in sync with `version` in `lakefile.lean`.
-/

namespace LeanChat

/-- Application version (semantic versioning). -/
def version : String := "0.1.0"

/-- The line printed by `--version` for a given program name. -/
def versionLine (prog : String) : String :=
  s!"{prog} {version} (Lean {Lean.versionString})"

end LeanChat
