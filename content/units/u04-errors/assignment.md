# Assignment 4: Values, booleans and runtime errors

Boa expressions get their final shape: integers and booleans, comparisons,
floor division and modulo, and short-circuiting `and`/`or`. Evaluation can
now fail, with `typeError` or `divByZero`. LANGUAGE.md §4 and §6
("Expressions") are the reference for how everything behaves.

## Setting up: moving Units 1–3 out of the way

This unit defines a new `Boa.Expr` and a new `Boa.eval`, which clash with your
Unit 1 definitions. Move the old ones into their own namespace: in each of
your Unit 1–3 files, change `namespace Boa` to `namespace Boa.Arith` and
`end Boa` to `end Boa.Arith`. Nothing else should need to change, and your
project should still build. (The Unit 1–3 graders look for the old names in
`Boa`, so after this they won't pass if re-run. Your submissions keep their
results.)

Then put this unit's work in a new module, for example `Boa/Expr.lean`, and
import it from `Boa.lean`. It doesn't need to import the earlier units.

## Required interface

As before, names, argument order and types must match exactly. The types are
the ones in LANGUAGE.md §4 and §6. Keep the `deriving` clauses: the graders
compare values and errors with `==`.

```lean
namespace Boa

abbrev Ident := String

inductive Val where
  | int (n : Int)
  | bool (b : Bool)
  deriving Repr, DecidableEq

inductive UnOp where
  | neg | not
  deriving Repr, DecidableEq

inductive BinOp where
  | add | sub | mul | div | mod
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

inductive Expr where
  | lit (v : Val)
  | var (x : Ident)
  | unop (op : UnOp) (e : Expr)
  | binop (op : BinOp) (e₁ e₂ : Expr)
  | and (e₁ e₂ : Expr)
  | or (e₁ e₂ : Expr)
  deriving Repr, DecidableEq

inductive Error where
  | typeError | divByZero | assertFail
  deriving Repr, DecidableEq

abbrev Store := Ident → Val

def evalUnOp : UnOp → Val → Except Error Val := sorry
def evalBinOp : BinOp → Val → Val → Except Error Val := sorry
def eval (σ : Store) : Expr → Except Error Val := sorry

theorem eval_and_false (σ : Store) (e : Expr) :
    eval σ (.and (.lit (.bool false)) e) = .ok (.bool false) := sorry
theorem eval_or_true (σ : Store) (e : Expr) :
    eval σ (.or (.lit (.bool true)) e) = .ok (.bool true) := sorry

theorem not_not_counterexample :
    ∃ (σ : Store) (e : Expr), eval σ (.unop .not (.unop .not e)) ≠ eval σ e := sorry
theorem eval_not_not (σ : Store) (e : Expr) (b : Bool) (h : eval σ e = .ok (.bool b)) :
    eval σ (.unop .not (.unop .not e)) = eval σ e := sorry

theorem mul_zero_counterexample :
    ∃ (σ : Store) (e : Expr), eval σ (.binop .mul e (.lit (.int 0))) ≠ .ok (.int 0) := sorry
theorem eval_mul_zero (σ : Store) (e : Expr) (n : Int) (h : eval σ e = .ok (.int n)) :
    eval σ (.binop .mul e (.lit (.int 0))) = .ok (.int 0) := sorry

def fold : Expr → Expr := sorry
theorem eval_fold (σ : Store) (e : Expr) : eval σ (fold e) = eval σ e := sorry

end Boa
```

`assertFail` isn't used until Unit 6, but it's part of the type now, so that
`Error` doesn't change later.

## Problems

### P1 ★: operators

`evalUnOp` and `evalBinOp` apply an operator to values that have already been
computed:

- `neg` and `+ - * / %` take integers. `/` and `%` are **floor** division and
  modulo (`Int.fdiv` and `Int.fmod`), and a zero divisor gives `divByZero`.
- `not` takes a boolean.
- `< <= > >=` take two integers and give a boolean.
- `== !=` take two integers **or** two booleans, and give a boolean.
- Anything else, such as `true + 1` or `1 == true`, gives `typeError`.

*Hint:* the lecture's table shows which test cases tell floor division apart
from Lean's `/`. Check those cases with `#eval`.

### P2 ★: `eval`

- `lit v` is `v`, and `var x` is `σ x`.
- `unop` and `binop` evaluate their operands **left to right**, then apply the
  operator. The first error wins: in `(1 / 0) + (true + 1)`, the result is
  `divByZero`. Operands are evaluated before the operator is checked, so
  `true + (1 / 0)` is also `divByZero`, not `typeError`.
- `and`: evaluate the left side. If it's `false`, the result is `false`, and
  the right side is **not evaluated**. If it's `true`, the result is the right
  side's value, which must be a boolean. If the left side isn't a boolean,
  that's a `typeError`.
- `or` is the same, but stops on `true`.

Write it with `do` notation.

### P3 ★: short-circuiting

Prove `eval_and_false` and `eval_or_true`. They hold for **every** `e`,
including ones that would fail, and that's the point of short-circuiting.

### P4 ★★: identities that need a hypothesis

In Unit 1's language, `not (not e)` would be `e` and `e * 0` would be `0` for
every `e`. Not any more.

- Prove `not_not_counterexample`: find an expression where `not (not e)` and
  `e` evaluate differently, and prove that they do. Then prove `eval_not_not`,
  which says the identity holds when `e` evaluates to a boolean.
- Do the same for `e * 0`: `mul_zero_counterexample`, then `eval_mul_zero`.

These are the counterexample-then-hypothesis pattern from the lecture. Before
you write any Lean, work out each counterexample on paper. How many
*different* reasons are there for `e * 0` not to be `0`?

### P5 ★★: constant folding that preserves errors

`fold` works bottom-up, as in Unit 1, using exactly these rules:

| After folding the children | Result |
|---|---|
| `unop op (lit v)`, if `evalUnOp op v = .ok v'` | `lit v'` |
| `binop op (lit a) (lit b)`, if `evalBinOp op a b = .ok v` | `lit v` |
| `and (lit (bool false)) _` | `lit (bool false)` |
| `or (lit (bool true)) _` | `lit (bool true)` |

Nothing else changes. In particular, an operation that would **fail** stays as
it is: `fold (1 / 0)` is `1 / 0`, not some literal. In the `and`/`or` rules,
`_` means the right side is dropped, folded or not. In every other `and`/`or`
case, fold both sides.

Then prove `eval_fold`.

*Question to think about:* why isn't `and (lit (bool true)) e → e` on the
list? Find an `e` where it would be wrong.

*Hint:* this is Unit 1's `eval_fold` with `bind` added. After `split`, the
hypotheses about `fold a` and the induction hypotheses tell you what
`eval σ a` is. See "Proving things about `Except` code" in the lecture.

## Submitting

Commit, then click **Submit HEAD**.
