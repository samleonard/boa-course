# Lecture 6: Statements and big-step semantics

Boa gets statements: `skip`, `x := e`, `s₁; s₂`, `if`, and `assert`
(LANGUAGE.md §4 and §6). An expression produces a value. A statement
**changes the store**, or fails. This unit gives statements a meaning in two
ways, as an inductive relation and as a function, and proves that they agree.
Then it extends type soundness from expressions to statements.

The examples use a small language of bank-account commands. The "store" is a
single balance:

```lean
inductive Cmd where
  | skip
  | deposit (n : Nat)
  | withdraw (n : Nat)
  | seq (c₁ c₂ : Cmd)
  | ifAtLeast (limit : Nat) (c₁ c₂ : Cmd)
  deriving Repr

inductive Result where
  | ok (balance : Nat)
  | overdrawn
  deriving Repr, DecidableEq
```

`Result` plays the role of Boa's `Outcome`: either the run finishes normally
with a new state, or it stops with an error.

## Big-step semantics

A **big-step** semantics relates a command and a starting state to the final
result, in one judgment: `⟨c, b⟩ ⇓ r`, "running `c` from balance `b` ends in
`r`". As with typing in Unit 5, each rule becomes a constructor:

```lean
inductive Runs : Cmd → Nat → Result → Prop where
  | skip (b : Nat) : Runs .skip b (.ok b)
  | deposit (n b : Nat) : Runs (.deposit n) b (.ok (b + n))
  | withdraw_ok (n b : Nat) : n ≤ b → Runs (.withdraw n) b (.ok (b - n))
  | withdraw_fail (n b : Nat) : b < n → Runs (.withdraw n) b .overdrawn
  | seq_ok (c₁ c₂ : Cmd) (b b' : Nat) (r : Result) :
      Runs c₁ b (.ok b') → Runs c₂ b' r → Runs (.seq c₁ c₂) b r
  | seq_fail (c₁ c₂ : Cmd) (b : Nat) :
      Runs c₁ b .overdrawn → Runs (.seq c₁ c₂) b .overdrawn
  | if_yes (l : Nat) (c₁ c₂ : Cmd) (b : Nat) (r : Result) :
      l ≤ b → Runs c₁ b r → Runs (.ifAtLeast l c₁ c₂) b r
  | if_no (l : Nat) (c₁ c₂ : Cmd) (b : Nat) (r : Result) :
      b < l → Runs c₂ b r → Runs (.ifAtLeast l c₁ c₂) b r
```

Some things to notice:

- **Each way a command can end is its own rule.** `withdraw` has one rule for
  success and one for failure, each with the condition that selects it.
- **Errors need their own rules.** `seq_ok` runs `c₂` only after `c₁`
  finishes normally. `seq_fail` says that if `c₁` fails, the whole sequence
  fails, without running `c₂`. Leave `seq_fail` out and a failing `c₁` would
  make `seq c₁ c₂` have **no** result at all, which is a different claim.
- **The intermediate state is a premise.** `seq_ok` mentions `b'`, the
  balance between the two halves, but the conclusion doesn't. A derivation
  has to say what it is.

A derivation is a record of one complete run:

```lean
-- pay rent if you can, otherwise pay what you can
def month : Cmd := .seq (.deposit 1000) (.ifAtLeast 1500 (.withdraw 1500) (.withdraw 500))

example : Runs month 700 (.ok 200) :=
  .seq_ok _ _ 700 1700 _ (.deposit 1000 700)
    (.if_yes 1500 _ _ 1700 _ (by decide) (.withdraw_ok 1500 1700 (by decide)))
```

## The same thing as a function

Nothing here loops, so the meaning can also be a total function:

```lean
def run : Cmd → Nat → Result
  | .skip, b => .ok b
  | .deposit n, b => .ok (b + n)
  | .withdraw n, b => if n ≤ b then .ok (b - n) else .overdrawn
  | .seq c₁ c₂, b =>
    match run c₁ b with
    | .ok b' => run c₂ b'
    | .overdrawn => .overdrawn
  | .ifAtLeast l c₁ c₂, b => if l ≤ b then run c₁ b else run c₂ b

#eval run month 700     -- Result.ok 200
#eval run month 0       -- Result.ok 500
```

Why have both? The function runs, which the relation can't. The relation
extends to things the function can't express. Next unit adds `while`, and a
`while` loop can run forever. A Lean function must terminate, but a relation
can simply have no result for a run that never ends.

As in Unit 5, the two had better agree. Soundness goes by induction on the
command, following `run`'s recursion. `split` takes apart each `match` or
`if`, and `h ▸` rewrites a derivation's result with the equation `split`
gave:

```lean
theorem run_sound (c : Cmd) (b : Nat) : Runs c b (run c b) := by
  induction c generalizing b with
  | skip => exact .skip b
  | deposit n => exact .deposit n b
  | withdraw n =>
    simp only [run]
    split
    · next h => exact .withdraw_ok n b h
    · next h => exact .withdraw_fail n b (by omega)
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [run]
    split
    · next b' h => exact .seq_ok c₁ c₂ b b' _ (h ▸ ih₁ b) (ih₂ b')
    · next h => exact .seq_fail c₁ c₂ b (h ▸ ih₁ b)
  | ifAtLeast l c₁ c₂ ih₁ ih₂ =>
    simp only [run]
    split
    · next h => exact .if_yes l c₁ c₂ b _ h (ih₁ b)
    · next h => exact .if_no l c₁ c₂ b _ (by omega) (ih₂ b)
```

`generalizing b` is essential: in the `seq` case the second half starts from
`b'`, not `b`, so the induction hypothesis must work for every starting
balance.

Completeness goes by rule induction, and each case is a short computation:

```lean
theorem run_complete (c : Cmd) (b : Nat) (r : Result) (h : Runs c b r) : run c b = r := by
  induction h with
  | skip => rfl
  | deposit => rfl
  | withdraw_ok n b h => simp [run, h]
  | withdraw_fail n b h => simp [run]; omega
  | seq_ok _ _ _ _ _ _ _ ih₁ ih₂ => simp [run, ih₁, ih₂]
  | seq_fail _ _ _ _ ih => simp [run, ih]
  | if_yes _ _ _ _ _ h _ ih => simp [run, h, ih]
  | if_no _ _ _ _ _ h _ ih => simp [run, ih]; omega
```

## Determinism

A relation could, in principle, relate one start to several results.
**Determinism** says it doesn't. With `run_complete`, that's two lines: both
results equal `run c b`. It's also worth seeing the direct proof, because
Unit 7's loops make the function route unavailable, and the same pattern
comes back.

Induct on the first derivation, then use `cases` on the second to see which
rule built it. Pairs of rules with contradictory side conditions are ruled
out by `omega`:

```lean
theorem Runs.det {c : Cmd} {b : Nat} {r₁ r₂ : Result}
    (h₁ : Runs c b r₁) (h₂ : Runs c b r₂) : r₁ = r₂ := by
  induction h₁ generalizing r₂ with
  | skip => cases h₂; rfl
  | deposit => cases h₂; rfl
  | withdraw_ok n b h =>
    cases h₂ with
    | withdraw_ok => rfl
    | withdraw_fail _ _ h' => omega
  | withdraw_fail n b h =>
    cases h₂ with
    | withdraw_ok _ _ h' => omega
    | withdraw_fail => rfl
  | seq_ok c₁ c₂ b b' r _ _ ih₁ ih₂ =>
    cases h₂ with
    | seq_ok _ _ _ b'' _ h₁' h₂' =>
      cases ih₁ h₁'          -- both runs of c₁ agree, so b' = b''
      exact ih₂ h₂'
    | seq_fail _ _ _ h₁' => cases ih₁ h₁'
  | seq_fail c₁ c₂ b _ ih =>
    cases h₂ with
    | seq_ok _ _ _ _ _ h₁' _ => cases ih h₁'
    | seq_fail => rfl
  | if_yes l _ _ b r h _ ih =>
    cases h₂ with
    | if_yes _ _ _ _ _ _ h' => exact ih h'
    | if_no _ _ _ _ _ h' _ => omega
  | if_no l _ _ b r h _ ih =>
    cases h₂ with
    | if_yes _ _ _ _ _ h' _ => omega
    | if_no _ _ _ _ _ _ h' => exact ih h'
```

The `seq_ok` case is the interesting one. Each derivation picks its own
intermediate balance, `b'` and `b''`. The induction hypothesis for `c₁` says
the two runs of `c₁` agree, so `.ok b' = .ok b''`. `cases` on that equation
substitutes one for the other, and then the hypothesis for `c₂` applies.

`generalizing r₂` makes the induction hypothesis say "for **any** other
result" rather than "for the particular `r₂` we started with". Without it,
`ih₁` would be about `r₂` itself, the result of the whole sequence, and would
be useless for comparing the runs of `c₁`.

## Preserving an invariant

Type soundness for statements has two halves: a well-typed statement never
fails with `typeError`, and it leaves the store well-typed. The second half is
an **invariant**: a property of states that every run preserves. Here's a
smaller one. Commands that only move multiples of 10 keep a balance that's a
multiple of 10:

```lean
/-- Every amount is a multiple of 10. -/
inductive Round : Cmd → Prop where
  | skip : Round .skip
  | deposit (n : Nat) : n % 10 = 0 → Round (.deposit n)
  | withdraw (n : Nat) : n % 10 = 0 → Round (.withdraw n)
  | seq (c₁ c₂ : Cmd) : Round c₁ → Round c₂ → Round (.seq c₁ c₂)
  | ifAtLeast (l : Nat) (c₁ c₂ : Cmd) : Round c₁ → Round c₂ → Round (.ifAtLeast l c₁ c₂)

theorem Runs.round {c : Cmd} {b b' : Nat}
    (hc : Round c) (hb : b % 10 = 0) (h : Runs c b (.ok b')) : b' % 10 = 0 := by
  generalize hr : Result.ok b' = r at h
  induction h generalizing b' with
  | skip => cases hr; exact hb
  | deposit n b =>
    cases hr
    cases hc with
    | deposit _ hn => omega
  | withdraw_ok n b hnb =>
    cases hr
    cases hc with
    | withdraw _ hn => omega
  | withdraw_fail => cases hr
  | seq_ok c₁ c₂ b b₁ r _ _ ih₁ ih₂ =>
    cases hc with
    | seq _ _ hc₁ hc₂ => exact ih₂ hc₂ (ih₁ hc₁ hb rfl) hr
  | seq_fail => cases hr
  | if_yes _ _ _ _ _ _ _ ih =>
    cases hc with
    | ifAtLeast _ _ _ hc₁ _ => exact ih hc₁ hb hr
  | if_no _ _ _ _ _ _ _ ih =>
    cases hc with
    | ifAtLeast _ _ _ _ hc₂ => exact ih hc₂ hb hr
```

Three things make this proof work.

**The induction is on the run, not on the command.** In the `seq` case the
second command starts from the balance the first one produced. Only the
derivation mentions that balance, so only rule induction can give you a
hypothesis about it.

**Hypotheses about the command and the start state come along.** `hc` and
`hb` mention `c` and `b`, which change from rule to rule. `induction` notices
that and folds them into each induction hypothesis. That's why `ih₁` takes
`hc₁` and `hb` as arguments. In the `seq` case, `ih₁ hc₁ hb rfl` says the
middle balance is a multiple of 10, and that's what `ih₂` needs as its own
`hb`.

**`generalize` turns a pattern into a variable.** The derivation's result is
`.ok b'`, not a variable, and `induction` needs the result position to be a
plain variable to line it up with each rule's conclusion. `generalize hr :
Result.ok b' = r at h` replaces it with a fresh `r` and remembers
`hr : Result.ok b' = r`. In rules whose result is `.overdrawn`, `cases hr`
sees that `.ok _ = .overdrawn` is impossible. When the property you want
covers **every** result, as in Boa's statement type soundness, the result is
already a variable and you don't need this step.

## Reading

- *Concrete Semantics*, §7.1–7.2 (big-step semantics of IMP, and
  determinism).
- *Software Foundations*, vol. 1, "Imp", the `ceval` relation.
- *The Hitchhiker's Guide to Logical Verification*, "Operational Semantics".
