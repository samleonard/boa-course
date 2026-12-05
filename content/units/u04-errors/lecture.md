# Lecture 4: Values, errors and `Except`

Until now every Boa expression had a value. From this unit on, evaluation can
**fail**: dividing by zero is an error, and so is `true + 1`. Boa's
expressions also get their final shape (LANGUAGE.md §4), with booleans,
comparisons, division, and short-circuiting `and`/`or`.

## Untyped values

A Boa value is an integer or a boolean:

```lean
inductive Val where
  | int (n : Int)
  | bool (b : Bool)
```

The evaluator works on *untyped* expressions. Nothing stops you from writing
`true + 1`, so the evaluator must say what it means: a `typeError`. Unit 5
adds a type checker and proves that well-typed expressions never produce
`typeError`. Division by zero is different: no type checker can rule it out,
and Units 11–12 use verification for that.

## `Except`: computations that can fail

`Except ε α` is like `Option α`, except that failure carries a reason:
`.ok a` or `.error e`. Here's a small calculator with two ways to fail:

```lean
inductive CalcError where
  | divZero
  | tooBig
  deriving Repr, DecidableEq

def safeDiv (a b : Nat) : Except CalcError Nat :=
  if b = 0 then .error .divZero else .ok (a / b)

def cap (n : Nat) : Except CalcError Nat :=
  if n > 100 then .error .tooBig else .ok n
```

### `do` notation

Chaining steps that can fail by hand means checking each result. `do`
notation does that for you:

```lean
def compute (a b c : Nat) : Except CalcError Nat := do
  let x ← safeDiv a b      -- if this fails, compute fails with the same error
  let y ← cap (x + c)
  return y * 2

#eval compute 10 2 1      -- Except.ok 12
#eval compute 10 0 1      -- Except.error CalcError.divZero
#eval compute 10 2 999    -- Except.error CalcError.tooBig
```

- `let x ← m` runs `m`. If it's `.ok a`, `x` is `a` and the block continues.
  If it's `.error e`, the whole block stops with `.error e`.
- `return v` (or `pure v`) finishes with `.ok v`. `throw e` finishes with
  `.error e`.
- `match ← m with | … ` runs `m` and matches on its result.

`do` is only notation. Each `←` becomes a call to `bind`, just like
`Option.bind` in Unit 2:

```lean
def compute' (a b c : Nat) : Except CalcError Nat :=
  (safeDiv a b).bind fun x =>
  (cap (x + c)).bind fun y =>
  pure (y * 2)

example : compute = compute' := rfl
```

This is the key fact for proofs: **a proof about `do` code is a proof about
`bind`**.

### Testing

`Except` doesn't come with `==`, so `#guard compute 10 0 1 == .error .divZero`
fails to typecheck. One line in your file fixes that:

```lean
deriving instance DecidableEq for Except
```

## Proving things about `Except` code

Unfold the function, then unfold `bind` for `Except`. Once the first step's
result is known, `Except.bind` reduces:

```lean
theorem compute_zero (a c : Nat) : compute a 0 c = .error .divZero := by
  simp [compute, safeDiv, bind, Except.bind]
```

When the first step's result comes from a **hypothesis**, pass it to `simp`
as well, and the rest of the block is all that's left:

```lean
theorem compute_ok (a b c x : Nat) (h : safeDiv a b = .ok x) :
    compute a b c = (cap (x + c)).bind (fun y => pure (y * 2)) := by
  simp [compute, h, bind, Except.bind]
```

When you know *nothing* about the result, `split` on it, just as you did with
`match` in Unit 1. After unfolding `bind`, the goal contains a `match` on the
result, with one branch for `.error` and one for `.ok`:

```lean
theorem compute_err_or_ok (a b c : Nat) :
    (∃ e, compute a b c = .error e) ∨ (∃ n, compute a b c = .ok n) := by
  unfold compute
  simp only [bind, Except.bind]
  split
  · next e he => exact Or.inl ⟨e, rfl⟩
  · next x hx =>
    split
    · next e he => exact Or.inl ⟨e, rfl⟩
    · next y hy => exact Or.inr ⟨y * 2, rfl⟩
```

Those are the three moves: unfold `bind`; rewrite with what you know; `split`
on what you don't.

## Counterexamples

To show that a claimed law is **false**, prove that there is an input where it
fails. That's an existential, so you give a witness:

```lean
theorem safeDiv_not_total : ∃ a b, safeDiv a b ≠ .ok (a / b) :=
  ⟨1, 0, by intro h; cases h⟩
```

The last part proves `.error .divZero ≠ .ok 0`: assume they're equal, and
`cases h` sees that two different constructors can never be equal, which
closes the goal. Then find the hypothesis that makes the law true, and prove
that version:

```lean
theorem safeDiv_ok (a b : Nat) (hb : b ≠ 0) : safeDiv a b = .ok (a / b) := by
  simp [safeDiv, hb]
```

Finding the right hypothesis is the real work. A law that holds in a language
without errors often needs "and this part doesn't fail" once errors exist.

## Floor division

There are several ways to round integer division with negative numbers:

| | `-7 / 2` | `7 / -2` | `7 % -2` | used by |
|---|---|---|---|---|
| truncating (toward zero) | `-3` | `-3` | `1` | C, Java, Rust; `Int.tdiv`, `Int.tmod` |
| floor (toward −∞) | `-4` | `-4` | `-1` | **Python, Boa**; `Int.fdiv`, `Int.fmod` |
| Euclidean (remainder ≥ 0) | `-4` | `-3` | `1` | **Lean's `/` and `%` on `Int`** |

In every convention `a = b * (a / b) + a % b`. They differ in which way the
quotient rounds. Floor and Euclidean agree when the divisor is positive, so
it's easy to use Lean's `/` by mistake and not notice until a test with a
negative divisor fails. Lean also defines `x / 0 = 0`, so that `/` is a total
function. Boa makes it an error instead.

## Errors change which optimizations are correct

In Unit 1, `simplify` rewrote `e * 0` to `0`. With errors, that's wrong: if `e`
is `1 / 0`, the original fails and the rewritten one doesn't. An optimization
must preserve errors exactly as it preserves values. A correctness theorem
stated as `eval σ (opt e) = eval σ e`, over `Except`, says both at once.

Short-circuiting goes the other way. `false and e` is `false` **whatever `e`
is**, even if `e` would fail, so folding it is safe. Be careful about which
direction an identity holds in.

## Reading

- *Functional Programming in Lean*, "Monads", for `Except`, `do` and `bind`.
  The "Arithmetic expressions" example there is close to this unit.
- *Concrete Semantics*, §3.2 (boolean expressions with short-circuiting).
