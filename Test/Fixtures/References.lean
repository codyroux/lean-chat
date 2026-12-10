/-!
Fixture for the reference rules (`Audit.References`, Stage 46): constants that print directly, and
constants that print only through an allowed namespace. The test checks the rule reports exactly the
first.
-/

namespace RefFixture

namespace Out

/-- Allowed: the one place that prints. -/
def say (s : String) : IO Unit := IO.println s

def warnAll (ls : List String) : IO Unit := do
  for l in ls do IO.eprintln l

end Out

-- Violations -----------------------------------------------------------------------------------

def badPrint (s : String) : IO Unit := IO.println s!"From {s}"

def badStream : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn "raw"

partial def badLoop (n : Nat) : IO Unit := do
  if n == 0 then IO.eprint "done" else badLoop (n - 1)

def badLocal (s : String) : IO Unit := go s
where go (t : String) : IO Unit := IO.print t

-- Accepted -------------------------------------------------------------------------------------

def good (s : String) : IO Unit := Out.say s!"note: {s}"

def goodAll : IO Unit := Out.warnAll ["a", "b"]

end RefFixture
