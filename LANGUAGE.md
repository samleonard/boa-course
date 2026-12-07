# The Boa Language Specification

Boa is the toy language for this course. It is a small, statically typed,
imperative language with Python-flavoured syntax and built-in specifications
(`requires`, `ensures`, `invariant`, `assert`). It compiles to the **Boa
Virtual Machine (BVM)**, a stack machine.

This document describes the *full* language. You implement it in your own
project, one subset at a time (see §8, Feature schedule). This
document is the reference for how the language behaves. Each assignment's
required interface and autograder tests define the exact names and statements
for that unit. If an assignment and this document disagree, that's a bug in
the course; report it.

---

## 1. Example

```
# Sum of 1..n
program sum
  var n : int
  var i : int
  var s : int
requires n >= 0
ensures 2 * s == n * (n + 1)
{
  i := 0;
  s := 0;
  while i < n
    invariant 0 <= i and i <= n
    invariant 2 * s == i * (i + 1)
  {
    i := i + 1;
    s := s + i
  }
}
```

---

## 2. Lexical structure

| Token     | Definition                                                                |
|-----------|---------------------------------------------------------------------------|
| Comment   | `#` to end of line                                                        |
| Whitespace| spaces, tabs and newlines; not significant (no indentation rules)         |
| `INT`     | `[0-9]+` (no negative literals: `-5` is unary minus applied to `5`)       |
| `IDENT`   | `[A-Za-z_][A-Za-z0-9_]*`, not a keyword                                   |
| Keywords  | `program proc returns call var int bool requires ensures invariant if else while assert skip true false and or not` |
| Symbols   | `:= ; : , { } ( ) + - * / % == != < <= > >=`                              |

---

## 3. Concrete syntax

```ebnf
program  ::= proc* "program" IDENT decl* spec* block
proc     ::= "proc" IDENT "(" [ param { "," param } ] ")"
             "returns" "(" param ")" decl* spec* block
param    ::= IDENT ":" type
decl     ::= "var" IDENT ":" type
type     ::= "int" | "bool"
spec     ::= "requires" expr
           | "ensures" expr

block    ::= "{" [ stmt { ";" stmt } [ ";" ] ] "}"
stmt     ::= IDENT ":=" expr
           | IDENT ":=" "call" IDENT "(" [ expr { "," expr } ] ")"
           | "if" expr block [ "else" ( block | ifstmt ) ]
           | "while" expr { "invariant" expr } block
           | "assert" expr
           | "skip"

expr     ::= orExpr
orExpr   ::= andExpr { "or" andExpr }            # left-assoc
andExpr  ::= notExpr { "and" notExpr }           # left-assoc
notExpr  ::= "not" notExpr | cmpExpr
cmpExpr  ::= addExpr [ cmpOp addExpr ]           # non-associative
cmpOp    ::= "==" | "!=" | "<" | "<=" | ">" | ">="
addExpr  ::= mulExpr { ("+" | "-") mulExpr }     # left-assoc
mulExpr  ::= unary { ("*" | "/" | "%") unary }   # left-assoc
unary    ::= "-" unary | atom
atom     ::= INT | "true" | "false" | IDENT | "(" expr ")"
```

Precedence, from loosest to tightest: `or`, `and`, `not`, comparisons, `+ -`,
`* / %`, unary `-`. These follow Python, so `not a == b` means `not (a == b)`.

Assignment uses `:=` rather than Python's `=`, so that `=` in specifications and
Lean proofs always means mathematical equality.

### Desugaring (surface → abstract syntax)

- `{}` → `skip`
- `{ s₁; s₂; …; sₙ }` → `seq s₁ (seq s₂ (… sₙ))` (right-nested)
- `if e b` (no else) → `ite e b skip`
- `else if …` → `else { if … }`
- several `invariant`s → their conjunction with `and`; none → `true`
- several `requires` (or `ensures`) → their conjunction; none → `true`

---

## 4. Abstract syntax

This is the end-of-course shape of the required interface, in namespace `Boa`.
Earlier assignments require subsets of it; Units 1–3, for example, use
`Expr.num` before `Val` exists. Your project will change to match as the course
goes on.

```lean
abbrev Ident := String

inductive Ty | int | bool

inductive Val
  | int  (n : Int)
  | bool (b : Bool)

inductive UnOp  | neg | not
inductive BinOp | add | sub | mul | div | mod
                | eq | ne | lt | le | gt | ge

inductive Expr
  | lit   (v : Val)
  | var   (x : Ident)
  | unop  (op : UnOp) (e : Expr)
  | binop (op : BinOp) (e₁ e₂ : Expr)
  | and   (e₁ e₂ : Expr)        -- short-circuit, so not a BinOp
  | or    (e₁ e₂ : Expr)

inductive Stmt
  | skip
  | assign (x : Ident) (e : Expr)
  | seq    (s₁ s₂ : Stmt)
  | ite    (c : Expr) (s₁ s₂ : Stmt)
  | while  (c : Expr) (inv : Expr) (body : Stmt)
  | assert (e : Expr)
  | call   (x : Ident) (f : Ident) (args : List Expr)   -- x := call f(args)

structure Proc where
  params   : List (Ident × Ty)
  locals   : List (Ident × Ty)
  result   : Ident × Ty
  requires : Expr
  ensures  : Expr
  body     : Stmt

structure Program where
  name     : Ident
  procs    : List (Ident × Proc)
  decls    : List (Ident × Ty)
  requires : Expr
  ensures  : Expr
  body     : Stmt
```

[DESIGN.md](DESIGN.md) gives the rest of the end-of-course interface: the
semantics, checker, compiler and verifier, with their theorems.

---

## 5. Static semantics (typing)

A **context** `Γ : Ident → Option Ty` is built from the declarations.

### Expressions: `Γ ⊢ e : τ`

| Form                              | Rule                                               |
|-----------------------------------|----------------------------------------------------|
| `lit (int n)`                     | `: int`                                            |
| `lit (bool b)`                    | `: bool`                                           |
| `var x`                           | `: τ` if `Γ x = some τ`                            |
| `-e`                              | `e : int` ⇒ `: int`                                |
| `not e`                           | `e : bool` ⇒ `: bool`                              |
| `e₁ (+ - * / %) e₂`               | both `int` ⇒ `: int`                               |
| `e₁ (< <= > >=) e₂`               | both `int` ⇒ `: bool`                              |
| `e₁ (== !=) e₂`                   | both `τ`, for the same `τ` ⇒ `: bool`              |
| `e₁ and e₂`, `e₁ or e₂`           | both `bool` ⇒ `: bool`                             |

### Statements: `Γ ⊢ s ok`

- `skip` is ok.
- `x := e` is ok if `Γ x = some τ` and `Γ ⊢ e : τ`.
- `s₁; s₂` is ok if both are.
- `if c s₁ s₂` is ok if `c : bool` and both branches are ok.
- `while c inv s` is ok if `c : bool`, `inv : bool` and `s` is ok.
- `assert e` is ok if `e : bool`.

### Programs

A program is **well-formed** if its declared names are distinct, `requires` and
`ensures` have type `bool`, and the body is ok in the context the declarations
build. Using an undeclared variable is a type error.

Boa is stricter than Python here: `1 == true` is a static type error (in
Python it is `True`), and `and`/`or` take and return booleans only (in Python,
`0 and 5` evaluates to `0`).

---

## 6. Dynamic semantics

### Stores, errors and outcomes

```lean
abbrev Store := Ident → Val     -- total; unused names read as `int 0`

inductive Error   | typeError | divByZero | assertFail
inductive Outcome | normal (σ : Store) | error (err : Error)
```

The dynamic semantics is defined on *untyped* programs, so `typeError` can
happen. Type soundness (Unit 5 and later) proves that a well-typed program never
produces `typeError`. The remaining errors, `divByZero` and `assertFail`, are
what verification (Units 11–12) rules out.

A store `σ` is **well-typed** for `Γ` if `Γ x = some τ` implies `σ x` has type
`τ`. A store **fits** a list of declarations if it's well-typed for them and
every undeclared name holds `int 0`. A program starts in a store that fits its
declarations.

### Expressions: `⟦e⟧σ : Except Error Val`

- Operands are evaluated **left to right**, and the first error wins.
- `lit v` evaluates to `v`, and `var x` evaluates to `σ x`.
- Arithmetic is on mathematical integers (`Int`), with no overflow, just like
  Python's `int`.
- `/` and `%` are **floor** division and modulo, as in Python's `//` and `%`
  (Lean's `Int.fdiv` and `Int.fmod`, *not* Lean's default `/`, which rounds
  differently). For example, `-7 / 2 = -4`, `-7 % 2 = 1` and `7 % -2 = -1`.
- `e / 0` and `e % 0` give `divByZero`. (Lean defines `x / 0 = 0`; Boa does
  not.)
- `e₁ and e₂`: evaluate `e₁`. If it is `false`, the result is `false` and `e₂`
  is **not evaluated**, so `false and 1/0` is `false`. If it is `true`, the
  result is `e₂`, which must be a `bool`.
- `e₁ or e₂` works the same way, but short-circuits on `true`.
- An operand of the wrong kind (for example `true + 1`, or `1 == true`) gives
  `typeError`.

### Statements: big-step relation `⟨s, σ⟩ ⇓ o`

| Statement        | Behaviour                                                                     |
|------------------|-------------------------------------------------------------------------------|
| `skip`           | `normal σ`                                                                    |
| `x := e`         | if `⟦e⟧σ = ok v`, then `normal σ[x ↦ v]`; an error propagates                 |
| `s₁; s₂`         | run `s₁`; if it ends `normal σ'`, run `s₂` from `σ'`; an error propagates      |
| `if c s₁ s₂`     | `c` must evaluate to a bool; take the matching branch                          |
| `while c inv s`  | `c` false: `normal σ`. `c` true: run `s`, then the loop again. `inv` is **ignored** |
| `assert e`       | `true`: `normal σ`. `false`: `error assertFail`                               |

A **non-terminating** run has no outcome: there is no `o` with `⟨s, σ⟩ ⇓ o`.
Unit 9 adds an equivalent small-step semantics that can describe divergence
directly.

### Programs

**Partial correctness.** Program `p` is correct if, for every store `σ` that
fits `p`'s declarations and satisfies `⟦requires⟧σ = ok (bool true)`,
every outcome `o` with `⟨body, σ⟩ ⇓ o` is `normal σ'` with
`⟦ensures⟧σ' = ok (bool true)`.

**Total correctness** additionally requires that such an outcome exists.

Correctness implies no runtime errors. A program that can divide by zero or fail
an `assert` from a valid starting state is incorrect.

`ensures` cannot refer to the initial values of modified variables (there is no
`old(x)`). The workaround is a variable the body never assigns.

---

## 7. The Boa Virtual Machine (BVM)

Machine values are plain `Int`s, with booleans encoded as `0` (false) and `1`
(true).

```lean
inductive Instr
  | push (n : Int) | load (x : Ident) | store (x : Ident)
  | add | sub | mul | div | mod | neg
  | not | eq | lt | le
  | jmp (k : Int) | jz (k : Int) | jnz (k : Int)
  | fail

structure MState where
  pc    : Int
  stack : List Int
  store : Ident → Int
```

A step executes `code[pc]`:

| Instr       | Effect (unless noted, `pc := pc + 1`)                                  |
|-------------|------------------------------------------------------------------------|
| `push n`    | push `n`                                                               |
| `load x`    | push `store x`                                                         |
| `store x`   | pop `v`; `store := store[x ↦ v]`                                       |
| `add sub mul` | pop `b`, pop `a`; push `a op b`                                      |
| `div mod`   | pop `b`, pop `a`; if `b = 0`, **error** `divByZero`; else push `fdiv`/`fmod` |
| `neg`       | pop `a`; push `-a`                                                     |
| `not`       | pop `a`; push `1` if `a = 0`, else `0`                                 |
| `eq lt le`  | pop `b`, pop `a`; push `1` if `a op b`, else `0`                       |
| `jmp k`     | `pc := pc + 1 + k`                                                     |
| `jz k`      | pop `a`; if `a = 0`, `pc := pc + 1 + k`                                |
| `jnz k`     | pop `a`; if `a ≠ 0`, `pc := pc + 1 + k`                                |
| `fail`      | **error** `assertFail`                                                 |

- The machine **halts normally** when `pc = code.length`.
- It is **stuck** on stack underflow or when `pc` is outside `[0, code.length]`.
  Correctly compiled, well-typed programs never get stuck; this is part of the
  compiler correctness theorem.
- `!=`, `>`, `>=`, `and`, `or` and `assert` have no instruction of their own.
  The compiler expresses them with the instructions above; short-circuiting is
  done with jumps.

Unit 2 uses a smaller machine with no `pc`, no jumps and a read-only store:
`exec : Env → List Instr → List Int → Option (List Int)` with just
`push load add sub mul neg`, returning `none` on stack underflow.

---

## 8. Feature schedule

| Unit | Subset            | Adds                                                        |
|------|-------------------|-------------------------------------------------------------|
| 1–2  | Boa-Arith        | int literals, variables, `+ - *`, unary `-`; mini-BVM       |
| 3    | Boa-Arith        | store update, free variables, substitution                  |
| 4    | Boa-Expr         | `Val`, booleans, `/ %`, comparisons, `and or not`, errors   |
| 5    | Boa-Expr (typed) | type checker                                                |
| 6    | Boa-Straight     | `skip`, `:=`, `;`, `if`, `assert`                           |
| 7    | Boa-Loop         | `while`                                                     |
| 9    | (same)            | small-step semantics                                        |
| 10   | Boa-Loop         | full BVM with jumps; statement compiler                     |
| 11–12| Boa              | `invariant`, `requires`, `ensures`, programs                |
| 13   | Boa-Proc         | procedures with contracts (§9)                              |
| 14   | Boa-Proc         | concrete syntax, parser, CLI                                |

---

## 9. Procedures (Unit 13)

```
proc abs(x : int) returns (r : int)
  requires true
  ensures r >= 0 and (r == x or r == -x)
{
  if x < 0 { r := -x } else { r := x }
}

program main
  var a : int
  var b : int
ensures b * b == a * a
{
  b := call abs(a)
}
```

Procedures are first-order and may be recursive (including mutually). A
procedure has its own store: its parameters, its `var` locals and its result
variable. It can't see the caller's variables, so a call changes only the
variable it assigns to. Calls are statements, so expressions stay free of
side effects.

**Typing.** A procedure is well-formed if:

- its parameter, local and result names are distinct;
- its body is ok in the context they build;
- its body never assigns a parameter;
- `requires` and `ensures` have type `bool`;
- `ensures` mentions only parameters and the result.

`x := call f(a₁, …, aₙ)` is ok if `f` is declared with `n` parameters, each
`aᵢ` has its parameter's type, and `x` has the result's type. Procedure names
are distinct.

**Semantics.** `x := call f(a₁, …, aₙ)`:

1. evaluates the arguments left to right (the first error wins);
2. starts the callee in a store where:
   - every parameter holds its argument;
   - every local and the result hold their type's default (`int 0`,
     `bool false`);
   - every other name holds `int 0`;
3. runs the body. If it ends normally, then `x` gets the final value of the
   result variable. An error propagates.

Calling an undeclared procedure, or with the wrong number of arguments, is a
`typeError`. `requires` and `ensures` aren't checked at run time.

**Correctness.** A procedure is correct if every run of its body, from a
starting store that satisfies `requires`, ends normally in a store that
satisfies `ensures`. Verification is **modular**: a call is checked against
the callee's contract, never its body, so each procedure is verified once. A
program is correct (§6) if its procedures are correct and its body is.

The compiler doesn't handle calls (compiling them with a call stack is a
challenge exercise).

## 10. Other extensions (final projects)

These are not part of the core language. Each would be specified in this
document when someone takes it on.

- **Arrays:** `int[]` with indexing, length and an `outOfBounds` error.
- **`old(x)`** in `ensures`, and a `decreases` clause for total correctness.
- **Python front end:** translate a Python subset, via CPython's `ast` module
  and JSON, into Boa.
