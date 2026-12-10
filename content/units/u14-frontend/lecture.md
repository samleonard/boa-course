# Lecture 14: Front end and the end-to-end theorem

The verifier works on `Program` values. This unit turns it into a tool: Boa
source text goes in, and a verdict comes out. There are three pieces.
Embedded syntax lets you write Boa inside Lean files. A parser reads `.boa`
files. A command-line program ties it together. Then one theorem states what
the whole pipeline guarantees.

## Embedded syntax

Lean's parser is extensible. A **syntax category** is a new kind of thing
to parse, `syntax` declarations add rules to it, and **macros** say what
each rule means, by rewriting it into ordinary Lean terms. Here's a small
embedding of the bank language:

```lean
declare_syntax_cat bank_cmd (behavior := both)

syntax &"deposit" num : bank_cmd
syntax &"withdraw" num : bank_cmd
syntax &"skip" : bank_cmd
syntax:50 bank_cmd:50 "; " bank_cmd:51 : bank_cmd
syntax "if " &"balance" " >= " num " { " bank_cmd " } " &"else" " { " bank_cmd " }" : bank_cmd
syntax "(" bank_cmd ")" : bank_cmd

syntax "[bank| " bank_cmd " ]" : term

macro_rules
  | `([bank| deposit $n]) => `(Cmd.deposit $n)
  | `([bank| withdraw $n]) => `(Cmd.withdraw $n)
  | `([bank| skip]) => `(Cmd.skip)
  | `([bank| $a; $b]) => `(Cmd.seq [bank| $a] [bank| $b])
  | `([bank| if balance >= $l { $a } else { $b }]) =>
    `(Cmd.ifAtLeast $l [bank| $a] [bank| $b])
  | `([bank| ($c)]) => `([bank| $c])
```

A few details matter:

- `&"deposit"` is a **non-reserved** keyword. It matches the word `deposit`
  without making it a keyword everywhere. A plain `"deposit"` would stop
  anyone from naming a variable `deposit` in any file that imports this one.
- `(behavior := both)` lets a non-reserved keyword start a rule. Without it,
  a leading identifier is only ever read as an identifier.
- A non-reserved keyword can't sit **between** two parts of a rule (after
  the first operand, like `and` in `a and b`). There, the keyword has to be
  reserved, with `" and "`. Constructors named `.and` still work, but a
  variable can't be called `and` in files that import the syntax.
- Precedences (`:50`, `:51`) work as in Unit 1's grammar. This rule is
  left-associative.

The macros run when Lean elaborates a `[bank| … ]` term, so the result is
an ordinary `Cmd`. `rfl` checks it, and proofs about it are proofs about
the program:

```lean
def payday : Cmd := [bank|
  deposit 1000;
  if balance >= 1500 { withdraw 1500 } else { withdraw 500 } ]

#eval payday

example : [bank| deposit 1; deposit 2; deposit 3] =
    .seq (.seq (.deposit 1) (.deposit 2)) (.deposit 3) := rfl
```

## Parsing text

A `.boa` file is text, read at run time, so it needs a real parser. A
parser is a function from input to a result and the rest of the input,
which may fail. `StateT (List Char) (Except String)` is exactly that, and
`do` notation makes the code read like the grammar:

```lean
abbrev Parser := StateT (List Char) (Except String)

def peekChar : Parser (Option Char) := do return (← get).head?

def word : Parser String := do
  let cs ← get
  let w := cs.takeWhile Char.isAlpha
  if w.isEmpty then throw "expected a word"
  set (cs.drop w.length)
  return String.ofList w

def number : Parser Nat := do
  let cs ← get
  let ds := cs.takeWhile Char.isDigit
  if ds.isEmpty then throw "expected a number"
  set (cs.drop ds.length)
  return (String.ofList ds).toNat!

def spaces : Parser Unit := modify (·.dropWhile Char.isWhitespace)

def simpleCmd : Parser Cmd := do
  spaces
  match ← word with
  | "deposit" => spaces; return .deposit (← number)
  | "withdraw" => spaces; return .withdraw (← number)
  | "skip" => return .skip
  | w => throw s!"unknown command '{w}'"

/-- `c₁; c₂; …`, left-nested like the embedded syntax. -/
partial def cmds : Parser Cmd := do
  let mut c ← simpleCmd
  repeat
    spaces
    if (← peekChar) == some ';' then
      modify List.tail
      c := .seq c (← simpleCmd)
    else break
  return c

def parseCmds (s : String) : Except String Cmd := do
  let (c, rest) ← cmds.run s.toList
  if rest.isEmpty then return c else throw "trailing input"
```

Each grammar rule becomes a function. Repetition is a loop, choice is a
`match` on the next word, and precedence levels are functions that call the
next tighter level. Boa's parser works the same way, on a list of tokens
rather than characters, which makes keywords and two-character symbols
like `<=` easier.

The parser is `partial`, so Lean can't reason about it, and that's fine.
The end-to-end theorem doesn't trust the parser: it talks about the
`Program` the parser returned, whatever that is. A parser bug means
verifying the wrong program, which the round-trip test, `parse (print p) =
some p`, is there to catch.

```lean
#eval parseCmds "deposit 10; withdraw 3; skip"
#eval parseCmds "deposit 10; borrow 3"
```

## A command-line program

`main : List String → IO UInt32` is a program. It gets the command-line
arguments, and its result is the exit code. Here's one for the bank
language:

```lean
def balanceAfter : Cmd → Nat → Option Nat
  | .skip, b => some b
  | .deposit n, b => some (b + n)
  | .withdraw n, b => if n ≤ b then some (b - n) else none
  | .seq c₁ c₂, b => (balanceAfter c₁ b).bind (balanceAfter c₂)
  | .ifAtLeast l c₁ c₂, b => if l ≤ b then balanceAfter c₁ b else balanceAfter c₂ b
  | .whileAtLeast _ _, _ => none

def bankMain (args : List String) : IO UInt32 := do
  match args with
  | [src, start] =>
    match parseCmds src, start.toNat? with
    | .ok c, some b =>
      match balanceAfter c b with
      | some b' => IO.println s!"balance: {b'}"; return 0
      | none => IO.println "overdrawn"; return 1
    | .error e, _ => IO.eprintln s!"parse error: {e}"; return 2
    | _, none => IO.eprintln "the balance must be a number"; return 2
  | _ => IO.eprintln "usage: bank COMMANDS BALANCE"; return 2

#eval bankMain ["deposit 10; withdraw 30", "25"]

```

`lake exe` runs it after adding a `[[lean_exe]]` target to `lakefile.toml`.
Boa's `verify` command does something less obvious. It doesn't prove
anything itself, because proofs happen when Lean elaborates a file, not
when a program runs. Instead, it **writes** a Lean file containing the
program and the theorem `prog.Correct`, proved by `boa_vc`, and runs Lean
on it with `IO.Process.output`. If Lean accepts the file, the program is
verified, with the same guarantee as any other theorem.

To print the program into that file, `repr` is enough: the derived `Repr`
instances print constructor applications that Lean parses back.

## The end-to-end theorem

Everything the course built ends in one statement. For a source file that
parses to `p`, if `p` type-checks and its VCs are proved, then from every
starting state that fits the declarations and satisfies `requires`:

- either the program runs forever,
- or it ends normally, in a state satisfying `ensures`. In that case, the
  optimized, compiled BVM code, started on the same state, reaches the same
  final state.

The proof is short, because it only puts earlier theorems together: VC
soundness (Units 12 and 13), the optimizer's correctness (Unit 8), and the
compiler's correctness (Unit 10).

The fine print is just as important:

- **Partial correctness.** "Runs forever" is allowed. A `decreases` clause
  would rule it out (the Unit 12 challenge).
- **Compiled code only for programs without calls**, unless you did the
  Unit 13 challenge.
- **The machine's divergence isn't covered.** If the source runs forever,
  the theorem says nothing about the machine (the Unit 10 challenge).
- **The trusted base:** Lean's kernel, the definitions (are `BigStep` and
  `step` the semantics you meant?), and the specification itself. A proof
  that a program meets the wrong `ensures` is still a proof.

## Reading

- *Metaprogramming in Lean 4*, the chapters on syntax and macros.
- *Functional Programming in Lean*, the chapter on monad transformers, for
  `StateT` and `Except`.
