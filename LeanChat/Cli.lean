import LeanChat.Version

/-!
# Minimal command-line front end

Shared by `lean-chat` and `lean-chat-server`. Argument parsing (`parse`) is a pure function so it can be
unit-tested; `run` is the thin IO shell around it.

Commands are registered in a `Spec`. A command whose `handler` is `none` is listed in the help as
planned, with the stage that introduces it, and reports so if invoked.
-/

namespace LeanChat.Cli

/-- One subcommand of a program. -/
structure Command where
  name : String
  /-- One-line description shown in `--help`. -/
  summary : String
  /-- Stage of `docs/PLAN.md` that introduces the command. -/
  stage : Nat
  /-- Implementation, taking the remaining arguments and returning an exit code. -/
  handler : Option (List String → IO UInt32) := none

/-- Description of a program's command-line interface. -/
structure Spec where
  prog : String
  summary : String
  commands : List Command := []

/-- The result of parsing the command line. -/
inductive Action where
  | version
  | help
  | run (cmd : String) (args : List String)
  | unknown (cmd : String)
  deriving Repr, BEq

/-- Parse the command line against `spec`. Pure; no IO. -/
def parse (spec : Spec) : List String → Action
  | [] => .help
  | a :: rest =>
    if a == "--version" || a == "-V" || a == "version" then .version
    else if a == "--help" || a == "-h" || a == "help" then .help
    else if spec.commands.any (·.name == a) then .run a rest
    else .unknown a

/-- Render the help text. -/
def helpText (spec : Spec) : String :=
  let width := spec.commands.foldl (fun w c => max w c.name.length) 0
  let pad (s : String) : String := s.pushn ' ' (width - s.length)
  let line (c : Command) : String :=
    let status := if c.handler.isSome then "" else s!"  [planned: stage {c.stage}]"
    s!"  {pad c.name}  {c.summary}{status}"
  let cmds := if spec.commands.isEmpty then [] else "" :: "Commands:" :: spec.commands.map line
  String.intercalate "\n" <|
    [ s!"{spec.prog} — {spec.summary}",
      "",
      s!"Usage: {spec.prog} <command> [args...]",
      s!"       {spec.prog} --version | --help" ] ++ cmds

/-- Execute the parsed command line; returns the process exit code. -/
def run (spec : Spec) (args : List String) : IO UInt32 := do
  match parse spec args with
  | .version => IO.println (versionLine spec.prog); return 0
  | .help => IO.println (helpText spec); return 0
  | .unknown cmd =>
    IO.eprintln s!"{spec.prog}: unknown command '{cmd}' (try --help)"
    return 2
  | .run cmd rest =>
    match spec.commands.find? (·.name == cmd) with
    | some { handler := some h, .. } => h rest
    | some c =>
      IO.eprintln s!"{spec.prog}: '{cmd}' is not implemented yet (planned for stage {c.stage})"
      return 3
    | none => return 2  -- unreachable: `parse` only yields `.run` for registered commands

end LeanChat.Cli
