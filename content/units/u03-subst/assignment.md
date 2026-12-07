# Assignment 3: Stores, free variables and substitution

No new Boa syntax this time. You'll build the operations on environments and
expressions that later units rely on whenever a variable changes: updating a
store, finding the variables an expression depends on, and substitution.

Put this unit's work in a new module, for example `Boa/Subst.lean`, that
imports your Unit 1 module (`import Boa.Arith`), and import it from
`Boa.lean`. It uses `Expr`, `Env`, `eval` and `closed` from Unit 1.

## Required interface

As before, names, argument order and types must match exactly.

```lean
namespace Boa

-- [study] (ported to the full language in Unit 6, as core)
def update (env : Env) (x : String) (v : Int) : Env := sorry

-- [study] (ported to the full language in Unit 6, as core)
theorem update_same (env : Env) (x : String) (v : Int) : update env x v x = v := sorry

-- [study] (ported to the full language in Unit 6, as core)
theorem update_other (env : Env) (x y : String) (v : Int) (h : y ≠ x) :
    update env x v y = env y := sorry

-- [study]
theorem update_shadow (env : Env) (x : String) (v w : Int) :
    update (update env x v) x w = update env x w := sorry

-- [study]
theorem update_comm (env : Env) (x y : String) (v w : Int) (h : x ≠ y) :
    update (update env x v) y w = update (update env y w) x v := sorry

-- [study]
theorem update_self (env : Env) (x : String) : update env x (env x) = env := sorry

-- [study] (ported to the full language in Unit 13, as core)
def fv : Expr → List String := sorry

-- [study]
theorem closed_iff_fv (e : Expr) : closed e = true ↔ fv e = [] := sorry

-- [study] (ported to the full language in Unit 13, as core)
theorem eval_agree (env₁ env₂ : Env) (e : Expr) (h : ∀ x ∈ fv e, env₁ x = env₂ x) :
    eval env₁ e = eval env₂ e := sorry

-- [study]
theorem eval_update_not_fv (env : Env) (x : String) (v : Int) (e : Expr)
    (h : x ∉ fv e) :
    eval (update env x v) e = eval env e := sorry

-- [study]
def subst (x : String) (e' : Expr) : Expr → Expr := sorry

-- [study]
theorem eval_subst (env : Env) (x : String) (e' e : Expr) :
    eval env (subst x e' e) = eval (update env x (eval env e')) e := sorry

end Boa
```

## Problems

### P1 ★: `update`

`update env x v` is the environment that maps `x` to `v` and agrees with `env`
everywhere else. Then prove the two lemmas that say exactly that.

Almost every later proof about stores goes through these two lemmas instead of
unfolding `update`.

### P2 ★★: equations between stores

Prove that updating the same variable twice keeps only the second update
(`update_shadow`), that updates to **different** variables can be swapped
(`update_comm`), and that writing a variable's own value back changes nothing
(`update_self`).

These are equalities between *functions*. See "Equality of functions" in the
lecture.

*Question to think about:* why does `update_comm` need `x ≠ y`? What goes
wrong without it?

### P3 ★: free variables

`fv e` lists the variables that occur in `e`. Use list append to combine
children. The grader only checks which names are in the list, not their order
or whether any repeat. Then prove `closed_iff_fv`, which connects `fv` to
Unit 1's `closed`.

### P4 ★★: only the free variables matter

Prove `eval_agree`: if two environments agree on every free variable of `e`,
they give `e` the same value. Then prove `eval_update_not_fv`: updating a
variable that doesn't occur in `e` doesn't change its value.

*Hint:* for `eval_agree`, think about what the hypothesis `h` gives you for a
child of `add a b`, and what each induction hypothesis needs. Does `h` need to
be generalized?

*Hint:* `eval_update_not_fv` shouldn't need induction. Apply `eval_agree`,
then use P1.

### P5 ★★: the substitution lemma

`subst x e' e` replaces every `var x` in `e` with `e'`. It doesn't simplify or
fold anything. It also doesn't substitute again inside the inserted copies of
`e'`, so `subst "x" (add (var "x") (num 1)) (var "x")` is
`add (var "x") (num 1)`.

Then prove `eval_subst`. It's why the textbook assignment rule of Hoare logic
is correct (see the lecture).

*Hint:* only one case of the induction is interesting.

## Submitting

Commit, then click **Submit HEAD**.
