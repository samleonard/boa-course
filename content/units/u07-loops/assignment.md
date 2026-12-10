# Assignment 7: Loops and non-termination

Boa gets `while`. You'll add it to your Unit 6 definitions, replace `exec`
with an interpreter that takes fuel, and prove that the interpreter and the
big-step relation agree. Then you'll extend the type checker and type
soundness to loops. LANGUAGE.md §5 and §6 are the reference.

## Setting up

This unit changes Unit 6's definitions rather than adding new ones next to
them, so work in your Unit 6 module:

- Add the `while` constructor to `Stmt`, the five loop rules to `BigStep` and
  the loop rule to `StmtOk`, exactly as below.
- Delete `exec`, `exec_sound` and `exec_complete`. `exec` can't handle
  `while` (the lecture explains why). `execFuel` replaces it.
- Fix the proofs that break. Most need one new case each. `bigStep_det` needs
  a new proof (P4).

`update`, `update_same`, `update_other` and `Outcome` stay as they are.

A note on syntax: `while` is a keyword in Lean, so in `cases … with` and
`induction … with` the case is written `| «while» c inv s ih => …`. In
expressions, `.while c inv s` works as usual.

## Required interface

As before, names, argument order and types must match exactly. `Stmt`,
`BigStep` and `StmtOk` are given in full: copy them as they are.

```lean
namespace Boa

-- [core]
inductive Stmt where
  | skip
  | assign (x : Ident) (e : Expr)
  | seq (s₁ s₂ : Stmt)
  | ite (c : Expr) (s₁ s₂ : Stmt)
  | assert (e : Expr)
  | while (c inv : Expr) (body : Stmt)
  deriving Repr

-- [core] LANGUAGE.md §6 as rules
inductive BigStep : Stmt → Store → Outcome → Prop where
  | skip (σ : Store) : BigStep .skip σ (.normal σ)
  | assign_ok (x : Ident) (e : Expr) (σ : Store) (v : Val) :
      eval σ e = .ok v → BigStep (.assign x e) σ (.normal (update σ x v))
  | assign_err (x : Ident) (e : Expr) (σ : Store) (err : Error) :
      eval σ e = .error err → BigStep (.assign x e) σ (.error err)
  | seq_normal (s₁ s₂ : Stmt) (σ σ' : Store) (o : Outcome) :
      BigStep s₁ σ (.normal σ') → BigStep s₂ σ' o → BigStep (.seq s₁ s₂) σ o
  | seq_err (s₁ s₂ : Stmt) (σ : Store) (err : Error) :
      BigStep s₁ σ (.error err) → BigStep (.seq s₁ s₂) σ (.error err)
  | ite_true (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (o : Outcome) :
      eval σ c = .ok (.bool true) → BigStep s₁ σ o → BigStep (.ite c s₁ s₂) σ o
  | ite_false (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (o : Outcome) :
      eval σ c = .ok (.bool false) → BigStep s₂ σ o → BigStep (.ite c s₁ s₂) σ o
  | ite_err (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (err : Error) :
      eval σ c = .error err → BigStep (.ite c s₁ s₂) σ (.error err)
  | ite_int (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (n : Int) :
      eval σ c = .ok (.int n) → BigStep (.ite c s₁ s₂) σ (.error .typeError)
  | assert_true (e : Expr) (σ : Store) :
      eval σ e = .ok (.bool true) → BigStep (.assert e) σ (.normal σ)
  | assert_false (e : Expr) (σ : Store) :
      eval σ e = .ok (.bool false) → BigStep (.assert e) σ (.error .assertFail)
  | assert_err (e : Expr) (σ : Store) (err : Error) :
      eval σ e = .error err → BigStep (.assert e) σ (.error err)
  | assert_int (e : Expr) (σ : Store) (n : Int) :
      eval σ e = .ok (.int n) → BigStep (.assert e) σ (.error .typeError)
  | while_false (c inv : Expr) (s : Stmt) (σ : Store) :
      eval σ c = .ok (.bool false) → BigStep (.while c inv s) σ (.normal σ)
  | while_true (c inv : Expr) (s : Stmt) (σ σ' : Store) (o : Outcome) :
      eval σ c = .ok (.bool true) → BigStep s σ (.normal σ') →
      BigStep (.while c inv s) σ' o → BigStep (.while c inv s) σ o
  | while_body_err (c inv : Expr) (s : Stmt) (σ : Store) (err : Error) :
      eval σ c = .ok (.bool true) → BigStep s σ (.error err) →
      BigStep (.while c inv s) σ (.error err)
  | while_err (c inv : Expr) (s : Stmt) (σ : Store) (err : Error) :
      eval σ c = .error err → BigStep (.while c inv s) σ (.error err)
  | while_int (c inv : Expr) (s : Stmt) (σ : Store) (n : Int) :
      eval σ c = .ok (.int n) → BigStep (.while c inv s) σ (.error .typeError)

-- [core] `none` means out of fuel
def execFuel : Nat → Stmt → Store → Option Outcome := sorry
-- [core]
theorem execFuel_mono (n m : Nat) (s : Stmt) (σ : Store) (o : Outcome)
    (h : execFuel n s σ = some o) (hnm : n ≤ m) : execFuel m s σ = some o := sorry
-- [core]
theorem execFuel_sound (n : Nat) (s : Stmt) (σ : Store) (o : Outcome)
    (h : execFuel n s σ = some o) : BigStep s σ o := sorry
-- [core]
theorem execFuel_adequate (s : Stmt) (σ : Store) (o : Outcome)
    (h : BigStep s σ o) : ∃ n, execFuel n s σ = some o := sorry

-- [study]
theorem while_true_diverges (inv : Expr) (σ : Store) (o : Outcome) :
    ¬ BigStep (.while (.lit (.bool true)) inv .skip) σ o := sorry
-- [study]
theorem bigStep_det {s : Stmt} {σ : Store} {o₁ o₂ : Outcome}
    (h₁ : BigStep s σ o₁) (h₂ : BigStep s σ o₂) : o₁ = o₂ := sorry

-- [core] LANGUAGE.md §5 as rules
inductive StmtOk (Γ : Ctx) : Stmt → Prop where
  | skip : StmtOk Γ .skip
  | assign (x : Ident) (e : Expr) (τ : Ty) :
      Γ x = some τ → HasType Γ e τ → StmtOk Γ (.assign x e)
  | seq (s₁ s₂ : Stmt) : StmtOk Γ s₁ → StmtOk Γ s₂ → StmtOk Γ (.seq s₁ s₂)
  | ite (c : Expr) (s₁ s₂ : Stmt) :
      HasType Γ c .bool → StmtOk Γ s₁ → StmtOk Γ s₂ → StmtOk Γ (.ite c s₁ s₂)
  | assert (e : Expr) : HasType Γ e .bool → StmtOk Γ (.assert e)
  | while (c inv : Expr) (s : Stmt) :
      HasType Γ c .bool → HasType Γ inv .bool → StmtOk Γ s → StmtOk Γ (.while c inv s)

-- [core]
def checkStmt (Γ : Ctx) : Stmt → Bool := sorry
-- [core]
theorem checkStmt_sound (Γ : Ctx) (s : Stmt) (h : checkStmt Γ s = true) :
    StmtOk Γ s := sorry
-- [core]
theorem bigStep_typed (Γ : Ctx) (s : Stmt) (σ : Store) (o : Outcome)
    (hs : StmtOk Γ s) (hσ : StoreOk Γ σ) (h : BigStep s σ o) :
    o ≠ .error .typeError ∧ ∀ σ', o = .normal σ' → StoreOk Γ σ' := sorry

end Boa
```

The loop's `inv` is its invariant, for verification in Units 11–12. Running
a loop ignores it, but the checker requires it to be a `bool`. A loop with
several `invariant` lines in the source has their conjunction here.

## Problems

### P1 ★: the fuel interpreter [core]

Write `execFuel`, following LANGUAGE.md §6 and your Unit 6 `exec`. Zero fuel
gives `none`. Every recursive call uses one unit of fuel, and `none` from an
inner call propagates outwards. Then prove `execFuel_mono`.

*Hints:*

- Induct on `n`, generalizing everything else. In the successor case, `m`
  has to be a successor too, before `execFuel m` unfolds. The lecture's
  `obtain` line does that.
- The lecture's `runFuel_mono` has the same structure. Your `ite`, `assert`
  and `while` cases have more branches, from matching on `eval`.

### P2 ★★: soundness [core]

Prove `execFuel_sound`: an answer from the interpreter is a big-step
derivation.

*Question to think about:* in Unit 6, `exec_sound` was by induction on the
statement. Why does that fail here?

### P3 ★★: adequacy [core]

Prove `execFuel_adequate`: every big-step derivation is found with enough
fuel.

*Hint:* rule induction. The rules with two premises need `execFuel_mono`.

### P4 ★★: divergence and determinism [study]

Prove `while_true_diverges`: `while true { skip }` has no outcome at all.
Then prove `bigStep_det` again, now that `exec` is gone.

*Hints:*

- For divergence, follow the lecture's `spin`. `generalize` the statement,
  then induct on the derivation. In the `while_false` case, what does
  `eval σ (.lit (.bool true))` compute to?
- For determinism, there's a short proof from P1 and P3, and a direct proof
  by induction on `h₁` that extends your Unit 6 direct proof with five cases.
  Either one is fine.

### P5 ★★: types and loops [core]

Extend `checkStmt` and `checkStmt_sound` to `while`, then extend
`bigStep_typed`.

*Hints:*

- `checkStmt` checks the condition and the invariant are `bool`s and the body
  is well-typed.
- In `bigStep_typed`, the `while_true` case's induction hypothesis for the
  rest of the loop needs `StmtOk Γ (.while c inv s)` again. That's `hs`
  itself, but `cases hs` replaces it, so copy it first. See the lecture's
  `Runs.round`.

*Question to think about:* in Unit 6 you could have proved `bigStep_typed`
by induction on the statement instead, generalizing the stores and the
outcome and inverting `h` in each case. Which case makes that impossible now?

## Submitting

Commit, then click **Submit HEAD**.
