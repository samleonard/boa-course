# Assignment 8: Program equivalence and optimization

Your tool will optimize programs before compiling them, so the optimizer must
not change what a program does. You'll define program equivalence, prove the
congruence facts that let an optimizer work piece by piece, and then write
and verify Boa's statement optimizer.

## Setting up

Put this unit's work in a new module, for example `Boa/Optimize.lean`, that
imports your Unit 7 module, and import it from `Boa.lean`.

## Required interface

As before, names, argument order and types must match exactly. `Equiv` is
given in full.

```lean
namespace Boa

-- [core]
def Equiv (s₁ s₂ : Stmt) : Prop := ∀ σ o, BigStep s₁ σ o ↔ BigStep s₂ σ o

-- [core]
theorem Equiv.refl (s : Stmt) : Equiv s s := sorry
-- [core]
theorem Equiv.symm {s₁ s₂ : Stmt} (h : Equiv s₁ s₂) : Equiv s₂ s₁ := sorry
-- [core]
theorem Equiv.trans {s₁ s₂ s₃ : Stmt} (h₁ : Equiv s₁ s₂) (h₂ : Equiv s₂ s₃) :
    Equiv s₁ s₃ := sorry

-- [core]
theorem equiv_seq (s₁ s₁' s₂ s₂' : Stmt) (h₁ : Equiv s₁ s₁') (h₂ : Equiv s₂ s₂') :
    Equiv (.seq s₁ s₂) (.seq s₁' s₂') := sorry
-- [core]
theorem equiv_ite (c : Expr) (s₁ s₁' s₂ s₂' : Stmt) (h₁ : Equiv s₁ s₁') (h₂ : Equiv s₂ s₂') :
    Equiv (.ite c s₁ s₂) (.ite c s₁' s₂') := sorry
-- [core]
theorem equiv_while (c inv : Expr) (s s' : Stmt) (h : Equiv s s') :
    Equiv (.while c inv s) (.while c inv s') := sorry

-- [study]
theorem equiv_unroll (c inv : Expr) (s : Stmt) :
    Equiv (.while c inv s) (.ite c (.seq s (.while c inv s)) .skip) := sorry

-- [core]
def optimize : Stmt → Stmt := sorry
-- [core]
theorem optimize_correct (s : Stmt) : Equiv (optimize s) s := sorry
-- [core]
theorem optimize_typed (Γ : Ctx) (s : Stmt) (h : StmtOk Γ s) :
    StmtOk Γ (optimize s) := sorry

-- [study] (challenge)
def dce : Stmt → Stmt := sorry
-- [study] (challenge)
theorem dce_correct (s : Stmt) : Equiv (dce s) s := sorry

end Boa
```

## Problems

### P1 ★: an equivalence relation [core]

Prove `Equiv.refl`, `Equiv.symm` and `Equiv.trans`. Each is one line.

### P2 ★★: congruence [core]

Prove `equiv_seq`, `equiv_ite` and `equiv_while`.

*Hints:*

- For `seq` and `if`, inversion (`cases`) on the derivation is enough. Prove
  one direction as a helper, and get the other from it with `Equiv.symm`.
- For `while`, inversion isn't enough: follow the lecture's
  `whileAtLeast_congr`.

### P3 ★★: loop unrolling [study]

Prove `equiv_unroll`: a loop is equivalent to running its body once, if the
condition holds, followed by the loop.

*Question to think about:* this one needs only inversion, with no induction,
even though it's about a loop. Why?

### P4 ★★★: the optimizer [core]

Write `optimize`. Working bottom-up through the statement:

| Statement | Result |
|---|---|
| `x := e` | `x := simplify e` |
| `assert e` | `assert (simplify e)` |
| `s₁; s₂` | `optimize s₁; optimize s₂` |
| `if c s₁ s₂`, where `simplify c` is `lit (bool true)` | `optimize s₁` |
| `if c s₁ s₂`, where `simplify c` is `lit (bool false)` | `optimize s₂` |
| any other `if c s₁ s₂` | `if (simplify c) (optimize s₁) (optimize s₂)` |
| `while c inv s`, where `simplify c` is `lit (bool false)` | `skip` |
| any other `while c inv s` | `while (simplify c) inv (optimize s)` |
| `skip` | `skip` |

Leave invariants alone: they're never evaluated when the program runs. You
may add more rules if you prove them correct.

Then prove that it preserves behaviour and types.

*Hints:*

- `optimize_correct` is by induction on `s`. The `equiv_ite` and
  `equiv_while` from P2 keep the condition the same, but `optimize` changes
  it. Prove more general versions that also replace the condition `c` by a
  `c'` with `∀ σ, eval σ c = eval σ c'`. The P2 theorems follow from them.
  You'll want the same kind of lemma for `assign` and `assert`.
- For the pruning rules, prove lemmas such as: if
  `∀ σ, eval σ c = .ok (.bool true)`, then `Equiv s₁ (.ite c s₁ s₂)`. Then
  chain them with `Equiv.trans`, as `opt_correct` does with `if_zero`.
- `eval_simplify` turns a fact about `simplify c` into one about `c`.
- `optimize_typed` is by induction on `h`, and uses `simplify_typed`, which
  is why Unit 5 proved it.

*Questions to think about:* `assert (lit (bool true))` → `skip` isn't on the
list. Would it be correct? And there's no rule for a `while` whose condition
simplifies to `true`. What can such a loop do, and is there anything simpler
that's equivalent to it?

### P5 ★★★: dead assignments [study] (challenge)

An assignment is **dead** if its value is never read before the variable is
assigned again. Write `dce`, which removes dead assignments, and prove it
correct. At minimum, it must remove the first assignment in
`x := 1; x := 2`. It must not remove the first assignment in
`x := 1 / 0; x := 2`, because that one fails, and `dce_correct` won't let it.

*Hints:*

- A general version uses **liveness**: which variables might be read before
  they're next written. You compute it backwards from the end of the
  statement. At the end, every variable is live, because `Equiv` compares
  whole final stores.
- The proof needs "evaluation only depends on the variables an expression
  reads". That's Unit 3's free variables and its agreement lemma, ported to
  `Val`.
- Loops make liveness a fixed point. A version that only looks at straight
  code, and leaves loops alone, is a fine place to stop.

## Submitting

Commit, then click **Submit HEAD**.
