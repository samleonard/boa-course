# Assignment 14: Front end and the end-to-end theorem

You'll finish the tool: Boa syntax inside Lean files, a parser and a printer
for `.boa` files, the `boa` command, and the theorem that says what it all
guarantees.

## Setting up

Add modules for the syntax, the parser, the printer, the command-line tool
and the end-to-end theorem, for example `Boa/Syntax.lean`, `Boa/Parse.lean`,
`Boa/Print.lean`, `Boa/Cli.lean` and `Boa/EndToEnd.lean`. Import them from
`Boa.lean`. Then add the executable to `lakefile.toml`:

```toml
[[lean_exe]]
name = "boa"
root = "Main"
```

with a `Main.lean` that only calls your library:

```lean
import Boa

def main (args : List String) : IO UInt32 := Boa.cli args
```

## Required interface

```lean
namespace Boa

-- [core] LANGUAGE.md §3 desugaring
/-- `{ s₁; …; sₙ }`: right-nested, `skip` when empty. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (seqs ss)

-- [core]
/-- Several conditions: their conjunction, left to right; none: `true`. -/
def conj : List Expr → Expr
  | [] => .lit (.bool true)
  | e :: es => es.foldl .and e

-- [core] Embedded syntax: these terms, for the whole grammar of LANGUAGE.md §3.
--   [boa_expr| x + 1 ]               : Expr
--   [boa_stmt| x := call f(a, 2) ]   : Stmt
--   [boa| proc … program p … { … } ] : Program

-- [core]
def parse (src : String) : Except String Program := sorry

-- [core]
def Program.print (p : Program) : String := sorry

-- [core] `lake exe boa` runs this; the result is the exit code
def cli (args : List String) : IO UInt32 := sorry

-- [core]
theorem optimize_noCalls (s : Stmt) (h : NoCalls s) : NoCalls (optimize s) := sorry

-- [core]
/-- A verified program, from any starting state that fits its declarations and satisfies
    `requires`, either runs forever, or ends normally in a state satisfying `ensures`, and then
    its optimized, compiled code reaches that same state on the BVM. -/
theorem end_to_end (src : String) (p : Program) (σ : Store) (_hp : parse src = .ok p)
    (hwf : p.check = true) (hvc : p.VCs) (hnc : NoCalls p.body) (hσ : Fits p.decls σ)
    (hpre : holds σ p.requires) :
    (∃ σ', BigStep p.penv p.body σ (.normal σ') ∧ holds σ' p.ensures ∧
      Star (MStep (compile (optimize p.body)))
        ⟨0, [], encStore σ⟩ ⟨(compile (optimize p.body)).length, [], encStore σ'⟩) ∨
    (∀ o, ¬ BigStep p.penv p.body σ o) := sorry

end Boa
```

The CLI's commands:

| Command | Does |
|---|---|
| `boa check FILE` | parse and type-check; exit code 0 if both succeed |
| `boa run FILE [x=v …]` | run from the declared variables' defaults, with the given settings; print the final values; exit code 0 if it ends normally |
| `boa compile FILE` | print the BVM code of the optimized body (programs without calls) |
| `boa verify FILE` | write a Lean file proving `prog.Correct` with `boa_vc`, run Lean on it, and report |
| `boa print FILE` | print the program back as Boa source |

Any error exits with a code other than 0: a file that doesn't parse or
type-check, a run that ends in an error, unknown arguments.

## Problems

### P1 ★★: embedded syntax [core]

Declare syntax categories and macros for the whole grammar, desugared as
LANGUAGE.md §3 says. `boa_vc p` must prove the VCs of a program `p`
written with `[boa| … ]` (when they're true and within reach of `grind`),
so either expand straight into constructors or add your helpers to
`boa_vc`'s unfolding.

*Hints:*

- Use non-reserved keywords (`&"skip"`, `&"var"`, …) and
  `declare_syntax_cat … (behavior := both)`, so that words like `int` and
  `skip` don't become reserved everywhere. `and` and `or` come after an
  operand, and there a keyword has to be reserved: `" and "`.
- The grammar's precedence levels become syntax precedences. Comparisons
  don't chain: both sides of `==` are one level tighter.
- In a `macro_rules` pattern, annotate antiquotations next to repetitions
  (`$ds:boa_decl* $sp:boa_spec* $b:boa_block`), or a `*` can swallow the
  next one.
- `true` and `false` can be identifiers that your `ident` rule maps to
  literals.

### P2 ★★: the parser [core]

Write `parse`. It must accept exactly the grammar, including `#` comments,
and return the same `Program` as the embedded syntax does for the same text.
Errors are `.error` with a message.

*Hint:* tokenize first: keywords, identifiers, numbers, and symbols, with
two-character symbols tried first. Then write one function per grammar rule
over the token list, in `StateT (List Token) (Except String)`. `partial def`
is fine.

### P3 ★★: the printer [core]

Write `Program.print`. The grader checks that `parse (p.print) = .ok p` for
programs `parse` produced. Insert parentheses only where precedence needs
them.

*Question to think about:* the round trip fails for some `Program` values
that `parse` never produces. Which ones? (Think about `seq` and negative
literals.)

### P4 ★★: the tool [core]

Write `cli`. The grader calls it on files of its own and checks exit codes.
For `verify`, run `lake env lean FILE` with `IO.Process.output`. `lake exe`
sets the environment variable `LAKE` to its own path, which is more
reliable than assuming `lake` is on the `PATH`.

### P5 ★★★: the end-to-end theorem [core]

Prove `optimize_noCalls` and `end_to_end`.

*Hint:* case on whether the program has a run at all. If it does, VC
soundness says the run ends normally in `ensures`. Then the optimizer's
correctness gives a run of the optimized body, and compiler correctness
gives the machine run. Nothing about the parser is needed, which is the
point: the theorem is about whatever program the parser produced.

### Afterwards [study]

Run `boa verify` on the LANGUAGE.md §1 program and on your own, and try to
break things: a weak invariant, a wrong `ensures`, a missing `requires`.
Read the `grind` failure to see which VC failed.

## Submitting

Commit, then click **Submit HEAD**.
