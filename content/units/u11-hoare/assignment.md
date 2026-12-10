# Assignment 11: Hoare logic

You'll prove the Hoare rules for Boa as theorems about the big-step
semantics, then use them to prove five programs correct by hand. Unit 12
automates most of this; doing it by hand first shows what the automation has
to do.

## Setting up

Put the rules in a new module, for example `Boa/Hoare.lean`, that imports
your Unit 10 module, and the example programs in another, for example
`Boa/HoareEx.lean`. Import both from `Boa.lean`.

## Required interface

As before, names, argument order and types must match exactly. `Assn`,
`holds`, `isFalse` and `Hoare` are given in full, and so are the programs.

```lean
namespace Boa

-- [core]
abbrev Assn := Store → Prop

-- [core] a Boa boolean expression, read as an assertion
def holds (σ : Store) (e : Expr) : Prop := eval σ e = .ok (.bool true)
def isFalse (σ : Store) (e : Expr) : Prop := eval σ e = .ok (.bool false)

-- [core] partial correctness, including "no runtime errors"
def Hoare (pre : Assn) (s : Stmt) (post : Assn) : Prop :=
  ∀ σ o, pre σ → BigStep s σ o → ∃ σ', o = .normal σ' ∧ post σ'

-- [core]
theorem hoare_skip (Q : Assn) : Hoare Q .skip Q := sorry
-- [core]
theorem hoare_assign (x : Ident) (e : Expr) (Q : Assn) :
    Hoare (fun σ => ∃ v, eval σ e = .ok v ∧ Q (update σ x v)) (.assign x e) Q := sorry
-- [core]
theorem hoare_seq (A B C : Assn) (s₁ s₂ : Stmt) (h₁ : Hoare A s₁ B) (h₂ : Hoare B s₂ C) :
    Hoare A (.seq s₁ s₂) C := sorry
-- [core]
theorem hoare_if (P Q : Assn) (c : Expr) (s₁ s₂ : Stmt)
    (hc : ∀ σ, P σ → holds σ c ∨ isFalse σ c)
    (h₁ : Hoare (fun σ => P σ ∧ holds σ c) s₁ Q) (h₂ : Hoare (fun σ => P σ ∧ isFalse σ c) s₂ Q) :
    Hoare P (.ite c s₁ s₂) Q := sorry
-- [core]
theorem hoare_while (I : Assn) (c inv : Expr) (s : Stmt)
    (hc : ∀ σ, I σ → holds σ c ∨ isFalse σ c)
    (hs : Hoare (fun σ => I σ ∧ holds σ c) s I) :
    Hoare I (.while c inv s) (fun σ => I σ ∧ isFalse σ c) := sorry
-- [core]
theorem hoare_assert (Q : Assn) (e : Expr) : Hoare (fun σ => holds σ e ∧ Q σ) (.assert e) Q := sorry
-- [core]
theorem hoare_consequence (A A' B B' : Assn) (s : Stmt) (h : Hoare A s B)
    (hA : ∀ σ, A' σ → A σ) (hB : ∀ σ, B σ → B' σ) : Hoare A' s B' := sorry

-- [study]
def swapProg : Stmt :=
  .seq (.assign "t" (.var "x")) (.seq (.assign "x" (.var "y")) (.assign "y" (.var "t")))
-- [study]
theorem swap_correct (a b : Val) :
    Hoare (fun σ => σ "x" = a ∧ σ "y" = b) swapProg (fun σ => σ "x" = b ∧ σ "y" = a) := sorry

-- [study]
def maxProg : Stmt :=
  .ite (.binop .lt (.var "x") (.var "y")) (.assign "m" (.var "y")) (.assign "m" (.var "x"))
-- [study]
theorem max_correct (a b : Int) :
    Hoare (fun σ => σ "x" = .int a ∧ σ "y" = .int b) maxProg (fun σ => σ "m" = .int (max a b)) := sorry

-- [study]
def sumInv : Expr :=
  .and (.and (.binop .le (.lit (.int 0)) (.var "i")) (.binop .le (.var "i") (.var "n")))
    (.binop .eq (.binop .mul (.lit (.int 2)) (.var "s"))
      (.binop .mul (.var "i") (.binop .add (.var "i") (.lit (.int 1)))))

-- [study]
def sumProg : Stmt :=
  .seq (.assign "i" (.lit (.int 0))) (.seq (.assign "s" (.lit (.int 0)))
    (.while (.binop .lt (.var "i") (.var "n")) sumInv
      (.seq (.assign "i" (.binop .add (.var "i") (.lit (.int 1))))
            (.assign "s" (.binop .add (.var "s") (.var "i"))))))
-- [study]
theorem sum_correct (n : Int) :
    Hoare (fun σ => σ "n" = .int n ∧ 0 ≤ n) sumProg
      (fun σ => ∃ s, σ "s" = .int s ∧ 2 * s = n * (n + 1)) := sorry

-- [study]
def divProg : Stmt :=
  .seq (.assign "q" (.lit (.int 0))) (.seq (.assign "r" (.var "x"))
    (.while (.binop .ge (.var "r") (.var "y")) (.lit (.bool true))
      (.seq (.assign "r" (.binop .sub (.var "r") (.var "y")))
            (.assign "q" (.binop .add (.var "q") (.lit (.int 1)))))))
-- [study]
theorem div_correct (a b : Int) :
    Hoare (fun σ => σ "x" = .int a ∧ σ "y" = .int b ∧ 0 ≤ a ∧ 0 < b) divProg
      (fun σ => ∃ q r, σ "q" = .int q ∧ σ "r" = .int r ∧ a = q * b + r ∧ 0 ≤ r ∧ r < b) := sorry

-- [study]
def gcdProg : Stmt :=
  .while (.binop .ne (.var "a") (.var "b")) (.lit (.bool true))
    (.ite (.binop .gt (.var "a") (.var "b"))
      (.assign "a" (.binop .sub (.var "a") (.var "b")))
      (.assign "b" (.binop .sub (.var "b") (.var "a"))))
-- [study]
theorem gcd_correct (x y : Int) :
    Hoare (fun σ => σ "a" = .int x ∧ σ "b" = .int y ∧ 0 < x ∧ 0 < y) gcdProg
      (fun σ => σ "a" = .int (Int.gcd x y)) := sorry

end Boa
```

`holds σ e` says `e` evaluates to `true` in `σ`. Conditions in the rules are
stated with `holds` and `isFalse` rather than with `eval` directly, which
Unit 12 relies on.

## Problems

### P1 ★★: the straight-line rules [core]

Prove `hoare_skip`, `hoare_assign`, `hoare_seq`, `hoare_assert` and
`hoare_consequence`.

*Hint:* each one is inversion on the run, `cases h`. In `hoare_assign`, the
`assign_err` case contradicts the precondition.

### P2 ★★: `if` and `while` [core]

Prove `hoare_if` and `hoare_while`.

*Hints:*

- The side condition `holds σ c ∨ isFalse σ c` rules out the error rules:
  the condition can't fail or be an integer.
- `hoare_while` is rule induction on the run, after `generalize`, as in the
  lecture's `triple_while`.

### P3 ★★: swap and max [study]

Prove `swap_correct` and `max_correct`.

*Hints:*

- Work through the program with `hoare_seq`, choosing the assertion between
  each pair of statements. For an assignment, use `hoare_consequence` with
  `hoare_assign`, and show your precondition implies the rule's.
- `simp [update]` evaluates lookups in an updated store, including deciding
  whether two variable names are equal.
- To compute a condition such as `holds σ (.binop .lt (.var "x") (.var "y"))`,
  unfold `holds` and `eval` and use what you know about `σ "x"` and
  `σ "y"`. Depending on how your `eval` is written, you may need `bind` and
  `Except.bind` in the `simp` set too.

### P4 ★★: sum and division [study]

Prove `sum_correct` and `div_correct`. The loop invariants are up to you:
`sumInv` is the program's own annotation, which `hoare_while` ignores, but
it's a good place to start.

*Hint:* the steps that multiply variables together are beyond `omega`.
`grind` does them. For the sum, the key step is
`2 * s = i * (i + 1) → 2 * (s + (i + 1)) = (i + 1) * (i + 1 + 1)`.

### P5 ★★★: GCD [study]

Prove `gcd_correct`, for subtraction-based GCD. The invariant relates the
current values' `Int.gcd` to the original values'.

*Hint:* `Int.gcd_sub_self_left`, `Int.gcd_sub_self_right` and `Int.gcd_self`
are in Lean's core library.

## Submitting

Commit, then click **Submit HEAD**.
