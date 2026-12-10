-- title: The tool
import Boa

set_option pp.fieldNotation.generalized false

open Boa

def dir : System.FilePath := ".boa-grader"

def write (name content : String) : IO String := do
  IO.FS.createDirAll dir
  let f := dir / name
  IO.FS.writeFile f content
  return f.toString

/-- The exit code, counting an uncaught exception as 1. -/
def code (args : List String) : IO UInt32 :=
  try cli args catch _ => pure 1

def expectCode (args : List String) (ok : UInt32 → Bool) : IO Unit := do
  let c ← code args
  unless ok c do throw (IO.userError s!"boa {" ".intercalate args}: exit code {c}")

#eval show IO Unit from do
  let good ← write "good.boa" "program sum var n : int var i : int var s : int
    requires n >= 0 ensures 2 * s == n * (n + 1)
    { i := 0; s := 0; while i < n invariant 0 <= i and i <= n invariant 2 * s == i * (i + 1)
      { i := i + 1; s := s + i } }"
  let div ← write "div.boa" "program d var x : int { x := 1 / x }"
  let typo ← write "typo.boa" "program t var x : int { x := true }"
  let syn ← write "syn.boa" "program t { x := }"
  expectCode ["check", good] (· == 0)
  expectCode ["check", typo] (· != 0)
  expectCode ["check", syn] (· != 0)
  expectCode ["run", good] (· == 0)
  expectCode ["run", good, "n=5"] (· == 0)
  expectCode ["run", div] (· != 0)
  expectCode ["run", div, "x=2"] (· == 0)
  expectCode ["compile", good] (· == 0)
  expectCode ["print", good] (· == 0)
  expectCode ["frobnicate", good] (· != 0)
  expectCode [] (· != 0)
