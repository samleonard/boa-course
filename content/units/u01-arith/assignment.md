# Assignment 1: Arithmetic expressions

The first piece of Boa: integer arithmetic with variables. You'll write an
evaluator and two optimizations, and prove both optimizations correct. See
LANGUAGE.md for how the full language behaves. For now there's no division,
and there are no booleans or errors, so every expression has a value.

Put this unit's work in a new module, for example `Boa/Arith.lean`, and import
it from `Boa.lean`. Everything goes in `namespace Boa`. You can delete
`Boa/Warmup.lean` or keep it, since later graders don't look at it.

## Required interface

As before, the names, argument order and types must match exactly. Helper
definitions and lemmas are up to you.

```lean
namespace Boa

-- [study]
inductive Expr where
  | num (n : Int)
  | var (x : String)
  | neg (e : Expr)
  | add (e₁ e₂ : Expr)
  | sub (e₁ e₂ : Expr)
  | mul (e₁ e₂ : Expr)
  deriving Repr, DecidableEq

-- [study]
abbrev Env := String → Int

-- [study]
def eval (env : Env) : Expr → Int := sorry

-- [study]
def fold : Expr → Expr := sorry
-- [study]
theorem eval_fold (env : Env) (e : Expr) : eval env (fold e) = eval env e := sorry

-- [study]
def closed : Expr → Bool := sorry
-- [study]
theorem fold_closed (env : Env) (e : Expr) (h : closed e = true) :
    fold e = .num (eval env e) := sorry

-- [study]
def simplify : Expr → Expr := sorry
-- [study]
theorem eval_simplify (env : Env) (e : Expr) : eval env (simplify e) = eval env e := sorry

end Boa
```

## Problems

### P1 ★: `eval`

Evaluate an expression in an environment, using ordinary integer arithmetic.
`var x` evaluates to `env x`.

### P2 ★★: constant folding

`fold` replaces every operation whose operands are **both literals, after
folding** with the literal it computes. It works bottom-up:

- `fold (add (num 1) (mul (num 2) (num 3)))` gives `num 7`.
- `fold (add (var "x") (mul (num 2) (num 3)))` gives `add (var "x") (num 6)`.
- `fold (add (add (var "x") (num 1)) (num 2))` is **unchanged**. Folding only
  combines literals that sit next to each other; it doesn't rearrange
  anything.

`neg` folds in the same way: `fold (neg (num 4))` gives `num (-4)`. Then prove
`eval_fold`.

### P3 ★★: closed expressions fold to a literal

`closed e` is `true` exactly when `e` contains no variables. Prove that
folding a closed expression gives a single literal, namely its value. Because
`e` has no variables, `env` doesn't matter, which is why the theorem works for
any `env`.

*Hint:* you'll need to get from `closed (add a b) = true` to facts about `a`
and `b`. Try `simp [closed] at h` and look at what `h` becomes.

### P4 ★★: algebraic simplification

`simplify` works bottom-up, like `fold`: simplify the children, then rewrite
the node using **exactly** these rules:

| Rewrite | |
|---|---|
| an operation whose operands are all literals (including `neg (num n)`) | the literal it computes (as in `fold`) |
| `e + 0`, `0 + e` | `e` |
| `e - 0` | `e` |
| `e * 1`, `1 * e` | `e` |
| `e * 0`, `0 * e` | `num 0` |
| `-(-e)` | `e` |

Nothing else changes. In particular, `0 - e` stays as it is, and nothing gets
reordered. For example, `simplify (mul (var "x") (add (num 2) (num (-2))))`
gives `num 0`, because the right child first simplifies to `num 0`. Then prove
`eval_simplify`.

*Hint:* see Technique 1 in the lecture.

*Looking ahead:* the rule `e * 0 → 0` is only correct because evaluating `e`
here can never fail. In Unit 4, Boa gains division and runtime errors, and
`(1 / 0) * 0` will have to stay an error. Watch for this rule breaking then.

## Submitting

Commit, then click **Submit HEAD**.
