# Assignment 5: Static types

Boa gets a type checker. You'll write it as a function, relate it to the
typing rules written as an inductive predicate, and prove what it buys you: a
well-typed expression never fails with `typeError`. LANGUAGE.md §5 is the
reference for the typing rules.

## Setting up

Put this unit's work in a new module, for example `Boa/Types.lean`, that
imports your Unit 4 module, and import it from `Boa.lean`.

`simplify_typed` (P4) is about **your** `simplify`, so get Unit 4's tests
passing first.

## Required interface

As before, names, argument order and types must match exactly. `HasType` is
given in full: copy it as it is. The graders build derivations with its
constructors.

```lean
namespace Boa

-- [core]
inductive Ty where
  | int | bool
  deriving Repr, DecidableEq

-- [core]
abbrev Ctx := Ident → Option Ty

-- [core]
def Val.ty : Val → Ty := sorry
-- [core] the result type, or `none` if the operand type is wrong
def UnOp.ty : UnOp → Ty → Option Ty := sorry
-- [core]
def BinOp.ty : BinOp → Ty → Ty → Option Ty := sorry

-- [core] LANGUAGE.md §5 as rules
inductive HasType (Γ : Ctx) : Expr → Ty → Prop where
  | lit (v : Val) : HasType Γ (.lit v) v.ty
  | var (x : Ident) (τ : Ty) : Γ x = some τ → HasType Γ (.var x) τ
  | unop (op : UnOp) (e : Expr) (τ τ' : Ty) :
      HasType Γ e τ → op.ty τ = some τ' → HasType Γ (.unop op e) τ'
  | binop (op : BinOp) (e₁ e₂ : Expr) (τ₁ τ₂ τ : Ty) :
      HasType Γ e₁ τ₁ → HasType Γ e₂ τ₂ → op.ty τ₁ τ₂ = some τ →
      HasType Γ (.binop op e₁ e₂) τ
  | and (e₁ e₂ : Expr) :
      HasType Γ e₁ .bool → HasType Γ e₂ .bool → HasType Γ (.and e₁ e₂) .bool
  | or (e₁ e₂ : Expr) :
      HasType Γ e₁ .bool → HasType Γ e₂ .bool → HasType Γ (.or e₁ e₂) .bool

-- [core] the checker
def typeOf (Γ : Ctx) : Expr → Option Ty := sorry

-- [core]
theorem typeOf_sound (Γ : Ctx) (e : Expr) (τ : Ty) (h : typeOf Γ e = some τ) :
    HasType Γ e τ := sorry

-- [study]
theorem typeOf_complete (Γ : Ctx) (e : Expr) (τ : Ty) (h : HasType Γ e τ) :
    typeOf Γ e = some τ := sorry
-- [study]
theorem HasType.unique {Γ : Ctx} {e : Expr} {τ₁ τ₂ : Ty}
    (h₁ : HasType Γ e τ₁) (h₂ : HasType Γ e τ₂) : τ₁ = τ₂ := sorry
-- [study]
instance (Γ : Ctx) (e : Expr) (τ : Ty) : Decidable (HasType Γ e τ) := sorry

-- [core]
theorem simplify_typed (Γ : Ctx) (e : Expr) (τ : Ty) (h : HasType Γ e τ) :
    HasType Γ (simplify e) τ := sorry

-- [core] `σ` gives every declared variable a value of its declared type
def StoreOk (Γ : Ctx) (σ : Store) : Prop := ∀ x τ, Γ x = some τ → (σ x).ty = τ

-- [core] type soundness
theorem eval_typed (Γ : Ctx) (σ : Store) (e : Expr) (τ : Ty)
    (h : HasType Γ e τ) (hσ : StoreOk Γ σ) :
    eval σ e ≠ .error .typeError ∧ ∀ v, eval σ e = .ok v → v.ty = τ := sorry

end Boa
```

The operator typing lives in `UnOp.ty` and `BinOp.ty`, so `HasType` needs only
one rule for all unary operators and one for all binary ones.

## Problems

### P1 ★: the checker [core]

Write `Val.ty`, `UnOp.ty`, `BinOp.ty` and `typeOf`, following the table in
LANGUAGE.md §5:

- `-` takes an `int`, and `not` a `bool`.
- `+ - * / %` take two `int`s and give an `int`. `< <= > >=` take two `int`s
  and give a `bool`.
- `== !=` take two values **of the same type**, either type, and give a
  `bool`.
- `and`/`or` take two `bool`s and give a `bool`.
- A variable has the type `Γ` gives it. An undeclared variable has no type.

Anything else has no type: `none`.

Check with `#eval` that `typeOf` rejects `1 == true` and accepts `1 / 0`.
Dividing by zero is a run-time error, not a type error.

### P2 ★★: the checker is sound [core]

Prove `typeOf_sound`. This is the direction the tool relies on: it runs
`typeOf`, and everything later is stated with `HasType`.

*Hint:* the hypothesis is about `typeOf`, so induct on `e`. Think about what
needs `generalizing`. For each operator case, you need to know what `typeOf`
returned for the operands, and to keep that as a hypothesis.

### P3 ★★: completeness, uniqueness and `Decidable` [study]

- Prove `typeOf_complete`. Now the hypothesis is a derivation.
- Prove `HasType.unique`: an expression has at most one type. There's a short
  proof using completeness, and a direct one by induction and inversion. Try
  both if you have time. Which needs `generalizing`?
- Replace the `sorry` in the `Decidable` instance so that `decide` can prove
  typing facts. Test it: write an example that `decide` proves and one it
  refutes.

### P4 ★★: `simplify` preserves types [core]

Prove `simplify_typed`. The tool type-checks the source program but compiles
the optimized one, and compiler correctness (Unit 10) assumes well-typed code.

*Hint:* when `simplify` folds `op` applied to literals, the new literal's type
comes from **running** the operator. So the heart of this proof is a fact
about `evalUnOp` and `evalBinOp`: given values of the types the operator
expects, a successful result has the type the operator promises. State it as
a lemma for each and prove it by cases. You'll need it again in P5, so state
it in a form that's useful there too. You'll also need to read the type of a
literal off a derivation: inversion.

If your `simplify` kept any restricted algebraic rules from Unit 4, each one
adds a case here.

### P5 ★★★: type soundness [core]

Prove `eval_typed`. Unlike the lecture's formulas, Boa expressions can fail
for reasons other than types: `divByZero`. So the theorem doesn't say
evaluation succeeds. It says it never fails *because of a type*, and when it
does succeed, the value has the predicted type.

*Hint:* rule induction on `h`. In each case, look at what each operand
evaluated to, keeping the equation: either it failed (and the error is passed
on, so the induction hypothesis says it isn't `typeError`), or it gave a value
whose type the induction hypothesis tells you. A lemma that turns "`v` has
type `bool`" into "`v` is `.bool b` for some `b`" is useful for `and`/`or`.

*Questions to think about:* where does `StoreOk` get used? What would go
wrong if `σ` could give a declared variable the wrong type? Unit 4 asked
which algebraic rules come back for well-typed expressions. Could `simplify`
use them, given `eval_simplify` as it's stated?

## Submitting

Commit, then click **Submit HEAD**.
