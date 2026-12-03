import LeanChat
import Test.Framework

/-! Smoke tests for the shared command-line front end and version information. -/

namespace LeanChat.Test.Unit.Cli
open LeanChat.Test LeanChat.Cli

def spec : Spec where
  prog := "demo"
  summary := "test program"
  commands := [
    { name := "hello", summary := "say hello", stage := 1, handler := some fun _ => pure 0 },
    { name := "later", summary := "not yet",   stage := 99 }
  ]

def suite : Suite := .mk "cli" do
  checkEq "no args → help"        (parse spec [])              .help
  checkEq "--help"                (parse spec ["--help"])      .help
  checkEq "-h"                    (parse spec ["-h"])          .help
  checkEq "--version"             (parse spec ["--version"])   .version
  checkEq "-V"                    (parse spec ["-V"])          .version
  checkEq "known command + args"  (parse spec ["hello", "a", "b"]) (.run "hello" ["a", "b"])
  checkEq "unknown command"       (parse spec ["nope"])        (.unknown "nope")
  checkEq "registered but planned" (parse spec ["later"])      (.run "later" [])
  checkEq "exit code: implemented" (← run spec ["hello"]) 0
  checkEq "exit code: planned"     (← run spec ["later"]) 3
  checkEq "exit code: unknown"     (← run spec ["nope"]) 2
  let help := helpText spec
  check "help lists commands" ((help.splitOn "hello").length > 1 && (help.splitOn "later").length > 1)
  check "help marks planned stage" ((help.splitOn "[planned: stage 99]").length > 1)
  check "version line has version" ((versionLine "demo").startsWith s!"demo {LeanChat.version} ")

end LeanChat.Test.Unit.Cli
