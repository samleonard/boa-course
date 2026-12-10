# Assignment 9: Small-step semantics

Boa gets a third semantics: one step at a time. You'll prove that it agrees
with the big-step semantics, show that a loop diverges in the positive sense
of "always one more step", and prove type soundness as progress and
preservation.

Everything here is **[study]** except `Star` and its two lemmas, which
Unit 10 uses to describe machine runs.

## Setting up

Put this unit's work in a new module, for example `Boa/SmallStep.lean`, that
imports your Unit 7 module, and import it from `Boa.lean`.

## Required interface

As before, names, argument order and types must match exactly. `Star`,
`Config`, `SmallStep` and `CfgOk` are given in full.

```lean
namespace Boa

-- [core]
inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Star r a a
  | step (a b c : α) : r a b → Star r b c → Star r a c

-- [core]
theorem Star.single {α : Type} {r : α → α → Prop} {a b : α} (h : r a b) : Star r a b := sorry
-- [core]
theorem Star.trans {α : Type} {r : α → α → Prop} {a b c : α}
    (h₁ : Star r a b) (h₂ : Star r b c) : Star r a c := sorry

-- [study]
inductive Config where
  | run (s : Stmt) (σ : Store)
  | done (o : Outcome)

-- [study] a loop unfolds into an `if`
inductive SmallStep : Config → Config → Prop where
  | skip (σ : Store) : SmallStep (.run .skip σ) (.done (.normal σ))
  | assign_ok (x : Ident) (e : Expr) (σ : Store) (v : Val) :
      eval σ e = .ok v → SmallStep (.run (.assign x e) σ) (.done (.normal (update σ x v)))
  | assign_err (x : Ident) (e : Expr) (σ : Store) (err : Error) :
      eval σ e = .error err → SmallStep (.run (.assign x e) σ) (.done (.error err))
  | seq_step (s₁ s₁' s₂ : Stmt) (σ σ' : Store) :
      SmallStep (.run s₁ σ) (.run s₁' σ') → SmallStep (.run (.seq s₁ s₂) σ) (.run (.seq s₁' s₂) σ')
  | seq_normal (s₁ s₂ : Stmt) (σ σ' : Store) :
      SmallStep (.run s₁ σ) (.done (.normal σ')) → SmallStep (.run (.seq s₁ s₂) σ) (.run s₂ σ')
  | seq_err (s₁ s₂ : Stmt) (σ : Store) (err : Error) :
      SmallStep (.run s₁ σ) (.done (.error err)) → SmallStep (.run (.seq s₁ s₂) σ) (.done (.error err))
  | ite_true (c : Expr) (s₁ s₂ : Stmt) (σ : Store) :
      eval σ c = .ok (.bool true) → SmallStep (.run (.ite c s₁ s₂) σ) (.run s₁ σ)
  | ite_false (c : Expr) (s₁ s₂ : Stmt) (σ : Store) :
      eval σ c = .ok (.bool false) → SmallStep (.run (.ite c s₁ s₂) σ) (.run s₂ σ)
  | ite_err (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (err : Error) :
      eval σ c = .error err → SmallStep (.run (.ite c s₁ s₂) σ) (.done (.error err))
  | ite_int (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (n : Int) :
      eval σ c = .ok (.int n) → SmallStep (.run (.ite c s₁ s₂) σ) (.done (.error .typeError))
  | assert_true (e : Expr) (σ : Store) :
      eval σ e = .ok (.bool true) → SmallStep (.run (.assert e) σ) (.done (.normal σ))
  | assert_false (e : Expr) (σ : Store) :
      eval σ e = .ok (.bool false) → SmallStep (.run (.assert e) σ) (.done (.error .assertFail))
  | assert_err (e : Expr) (σ : Store) (err : Error) :
      eval σ e = .error err → SmallStep (.run (.assert e) σ) (.done (.error err))
  | assert_int (e : Expr) (σ : Store) (n : Int) :
      eval σ e = .ok (.int n) → SmallStep (.run (.assert e) σ) (.done (.error .typeError))
  | while (c inv : Expr) (s : Stmt) (σ : Store) :
      SmallStep (.run (.while c inv s) σ) (.run (.ite c (.seq s (.while c inv s)) .skip) σ)

-- [study]
theorem smallStep_det {c c₁ c₂ : Config} (h₁ : SmallStep c c₁) (h₂ : SmallStep c c₂) :
    c₁ = c₂ := sorry

-- [study]
theorem bigStep_star {s : Stmt} {σ : Store} {o : Outcome} (h : BigStep s σ o) :
    Star SmallStep (.run s σ) (.done o) := sorry
-- [study]
theorem star_bigStep {s : Stmt} {σ : Store} {o : Outcome}
    (h : Star SmallStep (.run s σ) (.done o)) : BigStep s σ o := sorry

-- [study]
theorem while_true_diverges_small (inv : Expr) (σ : Store) (c : Config)
    (h : Star SmallStep (.run (.while (.lit (.bool true)) inv .skip) σ) c) :
    ∃ c', SmallStep c c' := sorry

-- [study]
theorem progress (s : Stmt) (σ : Store) : ∃ c, SmallStep (.run s σ) c := sorry

-- [study]
/-- A configuration that is well-typed, or a final one that isn't a type error. -/
def CfgOk (Γ : Ctx) : Config → Prop
  | .run s σ => StmtOk Γ s ∧ StoreOk Γ σ
  | .done (.normal σ) => StoreOk Γ σ
  | .done (.error err) => err ≠ .typeError

-- [study]
theorem preservation {Γ : Ctx} {c c' : Config} (h : SmallStep c c') (hc : CfgOk Γ c) :
    CfgOk Γ c' := sorry

end Boa
```

## Problems

### P1 ★: `Star` and determinism [core, with a study part]

Prove `Star.single` and `Star.trans` [core]. Then prove `smallStep_det`
[study].

*Hint:* for determinism, induct on `h₁` generalizing `c₂`, then `cases h₂`.
Most pairs of rules are ruled out by their conditions on `eval`; `simp_all`
handles those. The three `seq` rules need the induction hypothesis.

### P2 ★★: big-step to small-step [study]

Prove `bigStep_star`.

*Hint:* follow the lecture's `runs_star`. You need the `seq` lifting lemma
first, and it's used again for loops: after unfolding, a loop runs
`seq s (.while c inv s)`.

### P3 ★★★: small-step to big-step [study]

Prove `star_bigStep`.

*Hint:* the lecture's `step_ends` is the key lemma. Its loop case is the one
place where you need several big-step rules for one small step: the unfolded
loop's derivation has to be taken apart and put back together as a
derivation of the loop.

### P4 ★★: divergence [study]

Prove `while_true_diverges_small`: every configuration reachable from
`while true { skip }` can take another step.

*Hint:* find the set of reachable configurations, then follow the lecture's
`spin_small`.

### P5 ★★: progress and preservation [study]

Prove `progress` and `preservation`.

*Hints:*

- `progress` needs no typing: there's a rule for every situation, including
  conditions that evaluate to integers. Case on what `eval` returns, using
  `cases he : eval σ e`.
- In `preservation`, the error cases are where typing does its work. For
  `ite_int`, use `eval_typed` to show the condition can't evaluate to an
  integer. For the `.done (.error err)` cases, show `err` isn't `typeError`.

*Question to think about:* progress and preservation together say that a
well-typed run never ends in `typeError`. How does that follow? And how does
that compare with Unit 7's `bigStep_typed`?

## Submitting

Commit, then click **Submit HEAD**.
