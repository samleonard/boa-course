# Lecture 7: Loops and non-termination

Boa gets `while` (LANGUAGE.md §6). A loop can run forever, and that one fact
changes how we give statements a meaning. The function from Unit 6 no longer
works, so the relation does the defining, and a function with a **fuel**
limit does the running. Three theorems connect the two.

The examples continue last unit's bank-account language, which gets a loop:
"while the balance is at least `limit`, run `body`".

```lean
inductive Cmd where
  | skip
  | deposit (n : Nat)
  | withdraw (n : Nat)
  | seq (c₁ c₂ : Cmd)
  | ifAtLeast (limit : Nat) (c₁ c₂ : Cmd)
  | whileAtLeast (limit : Nat) (body : Cmd)
  deriving Repr

inductive Result where
  | ok (balance : Nat)
  | overdrawn
  deriving Repr, DecidableEq
```

## Why the function breaks

Add the obvious case to Unit 6's `run`:

```
  | .whileAtLeast l c, b =>
    if l ≤ b then
      match run c b with
      | .ok b' => run (.whileAtLeast l c) b'
      | .overdrawn => .overdrawn
    else .ok b
```

Lean rejects the whole definition:

```
fail to show termination for
  run
...
  failed to eliminate recursive application
    run (Cmd.whileAtLeast l c) b'
```

Every other recursive call is on a smaller command. This one is on the same
command, with a different balance. Nothing gets smaller, and nothing could:
`whileAtLeast 0 skip` really does run forever. A Lean function has to return
a value, so it can't describe that program.

Writing `partial def run` makes Lean accept it. The compiled code runs, and
`#eval` works. But Lean treats a `partial def` as an opaque constant that
has some value of the right type. It doesn't know the equations:

```
example : run .skip 5 = .ok 5 := by rfl         -- fails
example : run .skip 5 = .ok 5 := by simp [run]  -- `simp` made no progress
```

If you can't prove `run .skip 5 = .ok 5`, you can't prove anything about
`run`. `partial def` is for programs, not for definitions you reason about.

## Big-step rules for loops

The relation has no such problem. A loop gets three rules: the condition is
false, the body runs and the loop goes round again, or the body fails.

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
  | while_no (l : Nat) (c : Cmd) (b : Nat) :
      b < l → Runs (.whileAtLeast l c) b (.ok b)
  | while_yes (l : Nat) (c : Cmd) (b b' : Nat) (r : Result) :
      l ≤ b → Runs c b (.ok b') → Runs (.whileAtLeast l c) b' r →
      Runs (.whileAtLeast l c) b r
  | while_fail (l : Nat) (c : Cmd) (b : Nat) :
      l ≤ b → Runs c b .overdrawn → Runs (.whileAtLeast l c) b .overdrawn
```

`while_yes` has the loop itself as a premise, with the same command, like the
rejected `run`. That's fine here, because a constructor isn't a recursive
call. A derivation is a finite tree, so it can only record a loop that
**stops**, with one `while_yes` per iteration:

```lean
-- withdraw 100 at a time while there's at least 100
def drain : Cmd := .whileAtLeast 100 (.withdraw 100)

example : Runs drain 250 (.ok 50) :=
  .while_yes 100 _ 250 150 _ (by decide) (.withdraw_ok 100 250 (by decide))
    (.while_yes 100 _ 150 50 _ (by decide) (.withdraw_ok 100 150 (by decide))
      (.while_no 100 _ 50 (by decide)))
```

A run that never stops has no finite derivation, so it has no result. That's
how big-step semantics says "diverges": by saying nothing. Proving that
nothing can be said is rule induction again, with `generalize` because the
command isn't a variable:

```lean
theorem spin (b : Nat) (r : Result) : ¬ Runs (.whileAtLeast 0 .skip) b r := by
  intro h
  generalize hc : Cmd.whileAtLeast 0 .skip = c at h
  induction h with
  | while_yes _ _ _ _ _ _ _ _ _ ih => exact ih hc
  | while_no _ _ _ hl => cases hc; omega
  | while_fail _ _ _ _ hs => cases hc; cases hs
  | _ => cases hc
```

There's no base case to stand on. `while_no` needs `b < 0`. `while_fail`
needs `skip` to fail. `while_yes` needs a derivation of the same loop, which
is the induction hypothesis's job to rule out, and by induction it does. Every
other rule concludes about a different command, so `cases hc` discharges it.

## Running with fuel

To run programs, give the function a counter, **fuel**, that goes down by one
on every recursive call. When it reaches zero, give up and say so with
`none`:

```lean
def runFuel : Nat → Cmd → Nat → Option Result
  | 0, _, _ => none
  | _ + 1, .skip, b => some (.ok b)
  | _ + 1, .deposit n, b => some (.ok (b + n))
  | _ + 1, .withdraw n, b => some (if n ≤ b then .ok (b - n) else .overdrawn)
  | k + 1, .seq c₁ c₂, b =>
    match runFuel k c₁ b with
    | some (.ok b') => runFuel k c₂ b'
    | r => r
  | k + 1, .ifAtLeast l c₁ c₂, b => if l ≤ b then runFuel k c₁ b else runFuel k c₂ b
  | k + 1, .whileAtLeast l c, b =>
    if l ≤ b then
      match runFuel k c b with
      | some (.ok b') => runFuel k (.whileAtLeast l c) b'
      | r => r
    else some (.ok b)

#eval runFuel 10 drain 250                      -- some (Result.ok 50)
#eval runFuel 2 drain 250                       -- none
#eval runFuel 1000 (.whileAtLeast 0 .skip) 5    -- none
```

Lean accepts this by structural recursion on the fuel. `| r => r` passes on
both `some .overdrawn` and `none`, so running out of fuel in the middle
propagates outwards.

`none` is ambiguous on its own: the program might diverge, or it might just
need more fuel. The theorems below make the function trustworthy anyway.

## Three theorems

**Monotonicity.** Once the function gives an answer, more fuel gives the same
answer:

```lean
theorem runFuel_mono (k k' : Nat) (c : Cmd) (b : Nat) (r : Result)
    (h : runFuel k c b = some r) (hk : k ≤ k') : runFuel k' c b = some r := by
  induction k generalizing k' c b r with
  | zero => simp [runFuel] at h
  | succ k ih =>
    obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1 := ⟨k' - 1, by omega⟩
    have ih' : ∀ c b r, runFuel k c b = some r → runFuel k' c b = some r :=
      fun c b r h => ih k' c b r h (by omega)
    cases c with
    | skip | deposit | withdraw => simpa only [runFuel] using h
    | seq c₁ c₂ =>
      simp only [runFuel] at h ⊢
      split at h
      · next b' h₁ => rw [ih' _ _ _ h₁]; exact ih' _ _ _ h
      · next _ hne =>
        rw [ih' _ _ _ h]
        cases r <;> simp_all
    | ifAtLeast l c₁ c₂ =>
      simp only [runFuel] at h ⊢
      split at h
      · next hl => simp [hl, ih' _ _ _ h]
      · next hl => simp [hl, ih' _ _ _ h]
    | whileAtLeast l c =>
      simp only [runFuel] at h ⊢
      split at h
      · next hl =>
        simp only [hl, ite_true]
        split at h
        · next b' h₁ => rw [ih' _ _ _ h₁]; exact ih' _ _ _ h
        · next _ hne =>
          rw [ih' _ _ _ h]
          cases r <;> simp_all
      · next hl => simp [hl, h]
```

The induction is on the fuel, and the command changes from call to call, so
it's generalized along with everything else. Some details:

- `obtain ⟨k', rfl⟩ : ∃ j, k' = j + 1` rewrites `k'` as a successor, so that
  `runFuel k'` unfolds. It's possible because `k + 1 ≤ k'`.
- `ih'` packages the induction hypothesis for the one fuel level that
  matters, which keeps each case short.
- In the `| r => r` branches, `split` gives the fact `hne` that the result
  of the first part wasn't `some (.ok _)`. After rewriting with `ih'`, the
  goal is the same `match` on the same value, and `cases r <;> simp_all`
  checks both possibilities.
- When `split at h` splits on an expression that also appears in the goal,
  it replaces it in both. That's why the cases don't need to rewrite the
  goal by hand.

**Soundness.** Whatever the function answers, the relation agrees:

```lean
theorem runFuel_sound (k : Nat) (c : Cmd) (b : Nat) (r : Result)
    (h : runFuel k c b = some r) : Runs c b r := by
  induction k generalizing c b r with
  | zero => simp [runFuel] at h
  | succ k ih =>
    cases c with
    | skip => simp only [runFuel, Option.some.injEq] at h; subst h; exact .skip b
    | deposit n => simp only [runFuel, Option.some.injEq] at h; subst h; exact .deposit n b
    | withdraw n =>
      simp only [runFuel, Option.some.injEq] at h
      subst h
      split
      · next hn => exact .withdraw_ok n b hn
      · next hn => exact .withdraw_fail n b (by omega)
    | seq c₁ c₂ =>
      simp only [runFuel] at h
      split at h
      · next b' h₁ => exact .seq_ok c₁ c₂ b b' r (ih _ _ _ h₁) (ih _ _ _ h)
      · next _ hne =>
        cases r with
        | ok b' => exact absurd h (hne b')
        | overdrawn => exact .seq_fail c₁ c₂ b (ih _ _ _ h)
    | ifAtLeast l c₁ c₂ =>
      simp only [runFuel] at h
      split at h
      · next hl => exact .if_yes l c₁ c₂ b r hl (ih _ _ _ h)
      · next hl => exact .if_no l c₁ c₂ b r (by omega) (ih _ _ _ h)
    | whileAtLeast l c =>
      simp only [runFuel] at h
      split at h
      · next hl =>
        split at h
        · next b' h₁ => exact .while_yes l c b b' r hl (ih _ _ _ h₁) (ih _ _ _ h)
        · next _ hne =>
          cases r with
          | ok b' => exact absurd h (hne b')
          | overdrawn => exact .while_fail l c b hl (ih _ _ _ h)
      · next hl => cases h; exact .while_no l c b (by omega)
```

This is Unit 6's `run_sound` with two changes. The induction is on fuel, not
on the command, because the loop case calls the same command again. And the
hypothesis is `runFuel … = some r`, so the `none` cases never come up: they
can't equal `some r`.

**Adequacy.** If the relation has a result, some amount of fuel finds it:

```lean
theorem runFuel_adequate (c : Cmd) (b : Nat) (r : Result)
    (h : Runs c b r) : ∃ k, runFuel k c b = some r := by
  induction h with
  | skip => exact ⟨1, rfl⟩
  | deposit => exact ⟨1, rfl⟩
  | withdraw_ok n b hn => exact ⟨1, by simp [runFuel, hn]⟩
  | withdraw_fail n b hn => exact ⟨1, by simp [runFuel]; omega⟩
  | seq_ok _ _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁
    obtain ⟨k₂, h₂⟩ := ih₂
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp [runFuel, runFuel_mono _ _ _ _ _ h₁ (Nat.le_max_left k₁ k₂),
      runFuel_mono _ _ _ _ _ h₂ (Nat.le_max_right k₁ k₂)]
  | seq_fail _ _ _ _ ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨k + 1, by simp [runFuel, h]⟩
  | if_yes _ _ _ _ _ hl _ ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨k + 1, by simp [runFuel, hl, h]⟩
  | if_no _ _ _ _ _ hl _ ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨k + 1, by simp [runFuel, h]; omega⟩
  | while_no _ _ _ hl => exact ⟨1, by simp [runFuel]; omega⟩
  | while_yes _ _ _ _ _ hl _ _ ih₁ ih₂ =>
    obtain ⟨k₁, h₁⟩ := ih₁
    obtain ⟨k₂, h₂⟩ := ih₂
    refine ⟨max k₁ k₂ + 1, ?_⟩
    simp [runFuel, hl, runFuel_mono _ _ _ _ _ h₁ (Nat.le_max_left k₁ k₂),
      runFuel_mono _ _ _ _ _ h₂ (Nat.le_max_right k₁ k₂)]
  | while_fail _ _ _ hl _ ih =>
    obtain ⟨k, h⟩ := ih
    exact ⟨k + 1, by simp [runFuel, hl, h]⟩
```

This direction is rule induction, and the induction hypotheses are
existentials. With two premises, each comes with its own fuel, `k₁` and
`k₂`. Neither is enough for both halves, but `max k₁ k₂` is, by
monotonicity. That's what monotonicity is for.

Together, soundness and adequacy say: `Runs c b r` holds exactly when
`runFuel k c b = some r` for some `k`. A `none` with a big enough fuel
doesn't prove divergence, but a `some` is always right, and every finishing
run is found eventually.

## Determinism, again

Unit 6 proved determinism from the function. The total function is gone, but
fuel gives the same short proof. Both runs have some fuel, and `max` of the
two gives both answers at once:

```lean
theorem Runs.det {c : Cmd} {b : Nat} {r₁ r₂ : Result}
    (h₁ : Runs c b r₁) (h₂ : Runs c b r₂) : r₁ = r₂ := by
  obtain ⟨k₁, e₁⟩ := runFuel_adequate c b r₁ h₁
  obtain ⟨k₂, e₂⟩ := runFuel_adequate c b r₂ h₂
  have := runFuel_mono _ (max k₁ k₂) _ _ _ e₁ (Nat.le_max_left k₁ k₂)
  rw [runFuel_mono _ (max k₁ k₂) _ _ _ e₂ (Nat.le_max_right k₁ k₂)] at this
  exact (Option.some.inj this).symm
```

The direct proof from Unit 6 also extends: `while_yes` against `while_yes`
works like `seq_ok` against `seq_ok`.

## Invariants through loops

Last unit's `Round` property extends to loops: a loop whose body moves only
multiples of 10 keeps the balance a multiple of 10.

```lean
inductive Round : Cmd → Prop where
  | skip : Round .skip
  | deposit (n : Nat) : n % 10 = 0 → Round (.deposit n)
  | withdraw (n : Nat) : n % 10 = 0 → Round (.withdraw n)
  | seq (c₁ c₂ : Cmd) : Round c₁ → Round c₂ → Round (.seq c₁ c₂)
  | ifAtLeast (l : Nat) (c₁ c₂ : Cmd) : Round c₁ → Round c₂ → Round (.ifAtLeast l c₁ c₂)
  | whileAtLeast (l : Nat) (c : Cmd) : Round c → Round (.whileAtLeast l c)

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
  | while_no => cases hr; exact hb
  | while_yes l c b b₁ r _ _ _ ih₁ ih₂ =>
    have hloop := hc
    cases hc with
    | whileAtLeast _ _ hbody => exact ih₂ hloop (ih₁ hbody hb rfl) hr
  | while_fail => cases hr
```

In Unit 6, induction on the command would have worked too. Here it can't. In
`while_yes`, the rest of the loop is the **same** command, so induction on
commands has no hypothesis for it. Rule induction does: `ih₂` is about the
smaller derivation of the remaining iterations.

`ih₂` needs `Round` of the whole loop again. `cases hc` replaces `hc` with
the facts about the body, so `have hloop := hc` keeps a copy first.

## Reading

- *Software Foundations*, vol. 1, "ImpCEvalFun" (an evaluation function with
  fuel, and its agreement with `ceval`).
- *Concrete Semantics*, §7.2 (big-step semantics with `WHILE`).
