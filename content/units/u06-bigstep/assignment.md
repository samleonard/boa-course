# Assignment 6: Statements and big-step semantics

Boa gets statements: `skip`, assignment, sequencing, `if` and `assert`. There
are no loops yet, which is what Unit 7 adds. You'll port store update to the
full language, run statements with a function, check them with a type
checker, and extend type soundness to statements. LANGUAGE.md §5 and §6
("Statements") are the reference.

## Setting up

Put this unit's work in a new module, for example `Boa/Stmt.lean`, that
imports your Unit 5 module, and import it from `Boa.lean`.

## Required interface

As before, names, argument order and types must match exactly. `BigStep` and
`StmtOk` are given in full: copy them as they are.

```lean
namespace Boa

-- [core] ported from Unit 3, now for `Val`
def update (σ : Store) (x : Ident) (v : Val) : Store := sorry
-- [core]
@[simp] theorem update_same (σ : Store) (x : Ident) (v : Val) :
    update σ x v x = v := sorry
-- [core]
@[simp] theorem update_other (σ : Store) (x y : Ident) (v : Val) (h : y ≠ x) :
    update σ x v y = σ y := sorry

-- [core]
inductive Stmt where
  | skip
  | assign (x : Ident) (e : Expr)
  | seq (s₁ s₂ : Stmt)
  | ite (c : Expr) (s₁ s₂ : Stmt)
  | assert (e : Expr)
  deriving Repr

-- [core]
inductive Outcome where
  | normal (σ : Store)
  | error (err : Error)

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

-- [study] replaced by a fuel-based interpreter in Unit 7
def exec : Stmt → Store → Outcome := sorry
-- [study]
theorem exec_sound (s : Stmt) (σ : Store) : BigStep s σ (exec s σ) := sorry
-- [study]
theorem exec_complete (s : Stmt) (σ : Store) (o : Outcome) (h : BigStep s σ o) :
    exec s σ = o := sorry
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

-- [core] the statement checker
def checkStmt (Γ : Ctx) : Stmt → Bool := sorry
-- [core]
theorem checkStmt_sound (Γ : Ctx) (s : Stmt) (h : checkStmt Γ s = true) :
    StmtOk Γ s := sorry

-- [core] statement type soundness
theorem bigStep_typed (Γ : Ctx) (s : Stmt) (σ : Store) (o : Outcome)
    (hs : StmtOk Γ s) (hσ : StoreOk Γ σ) (h : BigStep s σ o) :
    o ≠ .error .typeError ∧ ∀ σ', o = .normal σ' → StoreOk Γ σ' := sorry

end Boa
```

`Outcome` has no `deriving`: it contains a `Store`, which is a function, and
functions can't be compared with `==`. The graders compare outcomes by
looking at particular variables.

## Problems

### P1 ★: `update` [core]

Port `update`, `update_same` and `update_other` from Unit 3. Stores now hold
`Val`s rather than integers, and the proofs shouldn't change. The `@[simp]`
attributes let `simp` use the two lemmas without being told, which later
units rely on.

### P2 ★★: running statements [study]

Write `exec`, which runs a statement, following LANGUAGE.md §6:

- `x := e` evaluates `e` and updates `x`. An error from `e` is the outcome.
- `s₁; s₂` runs `s₂` from the store `s₁` produced, unless `s₁` failed.
- `if` and `assert` need a boolean. An `int` is a `typeError`, and an error
  from the condition is the outcome.
- `assert e` with `e` false gives `assertFail`.

Then prove that `exec` agrees with `BigStep` in both directions.

*Hint:* the lecture's `run_sound` and `run_complete` have the same structure.
Which direction needs `generalizing`, and why?

### P3 ★★: determinism [study]

Prove `bigStep_det`. There's a two-line proof using P2. Also try the direct
proof, by induction on `h₁` and `cases` on `h₂`, because Unit 7's loops make
the two-line route unavailable. You don't have to submit the direct proof.

*Questions to think about:* in the direct proof, which pairs of rules can
both apply to the same statement and store, and what rules each pair out?
Where does `eval` being a function get used?

### P4 ★: the checker [core]

Write `checkStmt` and prove `checkStmt_sound`. Use your Unit 5 `typeOf`, and
`typeOf_sound` in the proof.

*Hint:* after unfolding `checkStmt`, `h` is a conjunction of `Bool`s.
`Bool.and_eq_true` and `beq_iff_eq` turn it into propositions you can take
apart.

### P5 ★★★: statement type soundness [core]

Prove `bigStep_typed`: a well-typed statement, run from a well-typed store,
never fails with `typeError`, and if it finishes normally the store is still
well-typed.

*Hints:*

- Induct on the run `h`, not on the statement. In the `seq` case, `s₂` starts
  from the store that `s₁` produced, and only the derivation tells you about
  that store. The lecture's `Runs.round` has the same shape.
- In each case, `cases hs` (inversion) gives you the typing facts for that
  statement. Your Unit 5 `eval_typed` does the work for every expression.
- The assignment case needs a lemma: updating a well-typed store at a
  declared variable, with a value of the declared type, gives a well-typed
  store. Prove it separately.
- The `ite_int` and `assert_int` cases can't happen in a well-typed program.
  Find the contradiction, as you did in Unit 5.

*Question to think about:* the outcome `o` is a variable here, so unlike the
lecture's `Runs.round`, you don't need `generalize`. Why is that, and what
would change if the theorem were only about normal outcomes?

## Submitting

Commit, then click **Submit HEAD**.
