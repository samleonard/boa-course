# Lecture 8: Program equivalence and optimization

An optimizer replaces one statement with another that is supposed to do the
same thing. This unit makes "does the same thing" precise, proves the facts
that let you replace part of a program, and proves an optimizer correct.

The examples use the bank-account language from Lecture 7, with its `Cmd`,
`Result` and `Runs` unchanged.

## Equivalence

Two commands are **equivalent** if they have the same results from every
starting balance:

```lean
def Same (c₁ c₂ : Cmd) : Prop := ∀ b r, Runs c₁ b r ↔ Runs c₂ b r
```

"The same results" covers everything a run can do. Both commands fail from
the same balances, finish with the same balance, and diverge from the same
balances, since diverging means having no result at all.

It's an equivalence relation, and each property is a one-liner on top of the
matching property of `↔`:

```lean
theorem Same.refl (c : Cmd) : Same c c := fun _ _ => Iff.rfl
theorem Same.symm {c₁ c₂ : Cmd} (h : Same c₁ c₂) : Same c₂ c₁ := fun b r => (h b r).symm
theorem Same.trans {c₁ c₂ c₃ : Cmd} (h₁ : Same c₁ c₂) (h₂ : Same c₂ c₃) : Same c₁ c₃ :=
  fun b r => (h₁ b r).trans (h₂ b r)
```

Proving two specific commands equivalent is inversion in one direction and
building a derivation in the other:

```lean
theorem deposit_deposit (m n : Nat) : Same (.seq (.deposit m) (.deposit n)) (.deposit (m + n)) := by
  intro b r
  constructor
  · intro h
    cases h with
    | seq_ok _ _ _ _ _ h₁ h₂ =>
      cases h₁
      cases h₂
      rw [Nat.add_assoc]
      exact .deposit _ _
    | seq_fail _ _ _ h₁ => cases h₁
  · intro h
    cases h
    rw [← Nat.add_assoc]
    exact .seq_ok _ _ _ _ _ (.deposit m b) (.deposit n (b + m))
```

## Optimizations that respect errors

"Withdraw 1, then deposit 1" looks like it does nothing. It doesn't, because
the withdrawal can fail:

```lean
theorem withdraw_deposit_not_skip : ¬ Same (.seq (.withdraw 1) (.deposit 1)) .skip := by
  intro h
  have : Runs (.seq (.withdraw 1) (.deposit 1)) 0 (.ok 0) := (h 0 (.ok 0)).2 (.skip 0)
  cases this with
  | seq_ok _ _ _ _ _ h₁ _ =>
    cases h₁ with
    | withdraw_ok _ _ hle => omega
```

To disprove an equivalence, pick one starting state where the two commands
disagree. Here, from balance 0, `skip` ends with `ok 0`, so the other side
would have to as well, and inverting its derivation leads to `1 ≤ 0`.

Boa has the same trap. `x := 1 / y; x := 2` isn't equivalent to `x := 2`,
because the first assignment fails when `y` is `0`. An optimization that
deletes code has to know that the deleted code can't fail.

## Congruence

An optimizer rewrites small pieces of a program in place. For that to be
correct, replacing a piece with an equivalent one must give an equivalent
whole. That property is called **congruence**: `Same` must be preserved by
every way of building a command from smaller ones.

For `seq`, write one direction as a helper, then use it twice, the second
time with the hypotheses flipped by `symm`:

```lean
theorem Same.seq {c₁ c₁' c₂ c₂' : Cmd} (h₁ : Same c₁ c₁') (h₂ : Same c₂ c₂') :
    Same (.seq c₁ c₂) (.seq c₁' c₂') := by
  have one : ∀ {c₁ c₁' c₂ c₂'}, Same c₁ c₁' → Same c₂ c₂' →
      ∀ b r, Runs (.seq c₁ c₂) b r → Runs (.seq c₁' c₂') b r := by
    intro c₁ c₁' c₂ c₂' h₁ h₂ b r h
    cases h with
    | seq_ok _ _ _ b' _ ha hb => exact .seq_ok _ _ _ b' _ ((h₁ _ _).1 ha) ((h₂ _ _).1 hb)
    | seq_fail _ _ _ ha => exact .seq_fail _ _ _ ((h₁ _ _).1 ha)
  exact fun b r => ⟨one h₁ h₂ b r, one h₁.symm h₂.symm b r⟩
```

Or write both directions out, which is fine when they're short:

```lean
theorem Same.ifAtLeast (l : Nat) {c₁ c₁' c₂ c₂' : Cmd} (h₁ : Same c₁ c₁') (h₂ : Same c₂ c₂') :
    Same (.ifAtLeast l c₁ c₂) (.ifAtLeast l c₁' c₂') := by
  intro b r
  constructor
  · intro h
    cases h with
    | if_yes _ _ _ _ _ hl hc => exact .if_yes _ _ _ _ _ hl ((h₁ _ _).1 hc)
    | if_no _ _ _ _ _ hl hc => exact .if_no _ _ _ _ _ hl ((h₂ _ _).1 hc)
  · intro h
    cases h with
    | if_yes _ _ _ _ _ hl hc => exact .if_yes _ _ _ _ _ hl ((h₁ _ _).2 hc)
    | if_no _ _ _ _ _ hl hc => exact .if_no _ _ _ _ _ hl ((h₂ _ _).2 hc)
```

For loops, inversion isn't enough. A `while_yes` derivation contains another
derivation of the **same** loop, and that one needs converting too, and so on
for every iteration. That's rule induction, with `generalize` because the
command isn't a variable:

```lean
theorem whileAtLeast_congr {l : Nat} {c c' : Cmd} (h : Same c c') {b : Nat} {r : Result}
    (hw : Runs (.whileAtLeast l c) b r) : Runs (.whileAtLeast l c') b r := by
  generalize hw' : Cmd.whileAtLeast l c = w at hw
  induction hw with
  | while_no _ _ _ hl => cases hw'; exact .while_no _ _ _ hl
  | while_yes _ _ _ b' _ hl hc _ _ ih₂ =>
    cases hw'; exact .while_yes _ _ _ b' _ hl ((h _ _).1 hc) (ih₂ rfl)
  | while_fail _ _ _ hl hc => cases hw'; exact .while_fail _ _ _ hl ((h _ _).1 hc)
  | _ => cases hw'

theorem Same.whileAtLeast (l : Nat) {c c' : Cmd} (h : Same c c') :
    Same (.whileAtLeast l c) (.whileAtLeast l c') :=
  fun _ _ => ⟨whileAtLeast_congr h, whileAtLeast_congr h.symm⟩
```

In the `while_yes` case, `(h _ _).1 hc` converts this iteration's run of the
body, and `ih₂ rfl` converts the rest of the loop. The `rfl` proves that the
rest of the loop is the same loop, which is what `hw'` asked for.

## An optimizer

Here is a small optimizer. It drops deposits of zero, and replaces
`ifAtLeast 0` with its first branch, since every balance is at least 0:

```lean
def opt : Cmd → Cmd
  | .seq c₁ c₂ => .seq (opt c₁) (opt c₂)
  | .ifAtLeast 0 c₁ _ => opt c₁
  | .ifAtLeast l c₁ c₂ => .ifAtLeast l (opt c₁) (opt c₂)
  | .whileAtLeast l c => .whileAtLeast l (opt c)
  | .deposit 0 => .skip
  | c => c

#eval opt (.seq (.deposit 0) (.ifAtLeast 0 (.withdraw 5) (.deposit 7)))
-- Cmd.seq (Cmd.skip) (Cmd.withdraw 5)
```

Its correctness proof has two kinds of step. The **local rewrites** each get
a lemma:

```lean
theorem if_zero (c₁ c₂ : Cmd) : Same c₁ (.ifAtLeast 0 c₁ c₂) := by
  intro b r
  constructor
  · intro h; exact .if_yes _ _ _ _ _ (Nat.zero_le b) h
  · intro h
    cases h with
    | if_yes _ _ _ _ _ _ hc => exact hc
    | if_no _ _ _ _ _ hl _ => omega

theorem deposit_zero : Same .skip (.deposit 0) := by
  intro b r
  constructor
  · intro h; cases h; exact .deposit 0 b
  · intro h; cases h; exact .skip b
```

The **recursion** is handled by congruence. Induction on the command gives
`Same (opt c₁) c₁` for each part, and congruence puts the parts back
together. `trans` chains a local rewrite after the recursive one:

```lean
theorem opt_correct (c : Cmd) : Same (opt c) c := by
  induction c with
  | skip | withdraw => exact .refl _
  | deposit n =>
    cases n with
    | zero => exact deposit_zero
    | succ n => exact .refl _
  | seq c₁ c₂ ih₁ ih₂ => exact ih₁.seq ih₂
  | ifAtLeast l c₁ c₂ ih₁ ih₂ =>
    cases l with
    | zero => exact ih₁.trans (if_zero c₁ c₂)
    | succ l => exact Same.ifAtLeast _ ih₁ ih₂
  | whileAtLeast l c ih => exact Same.whileAtLeast l ih
```

The `cases n` and `cases l` follow `opt`'s own patterns: `opt` treats `0` and
the other numbers differently, so the proof has to look at which one it has
before `opt` reduces.

Boa's optimizer changes more than the sub-statements: it also replaces each
expression with its simplified form. So its congruence lemmas need a second
kind of hypothesis, that the old and new expressions always evaluate the
same. Unit 4's `eval_simplify` is exactly that fact.

## Reading

- *Software Foundations*, vol. 2, "Equiv" (behavioural equivalence,
  congruence, and a verified constant-folding optimizer for Imp).
