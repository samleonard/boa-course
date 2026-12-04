# Lecture 2: A stack machine, a compiler, and generalizing the induction

## The shape of a compiler correctness theorem

Last unit, every transformation went from `Expr` to `Expr`, and its theorem
said "same `eval` before and after". A compiler changes language: the output
is code for a different machine, with its own semantics (here, an `exec`
function). The theorem connects the two semantics:

> running the compiled code gives the same result as evaluating the source.

Both sides are ordinary Lean functions, so this is still just an equation to
prove. What's new is that the obvious statement of it usually **can't be
proved by induction directly**. Most of this lecture is about why, and what to
do about it.

## Generalizing the induction hypothesis

Here is a list reversal that uses an **accumulator**, next to the obvious
version:

```lean
def rev {α : Type} : List α → List α
  | [] => []
  | x :: xs => rev xs ++ [x]

def itrev {α : Type} : List α → List α → List α
  | [], acc => acc
  | x :: xs, acc => itrev xs (x :: acc)
```

We want `itrev xs [] = rev xs`. Try induction:

```lean
theorem itrev_nil_attempt {α : Type} (xs : List α) : itrev xs [] = rev xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [itrev, rev]
    -- ih   : itrev xs [] = rev xs
    -- goal : itrev xs [x] = rev xs ++ [x]
    sorry
```

The goal is about `itrev xs [x]`, but the hypothesis is only about
`itrev xs []`. The recursive call changed the accumulator, and a hypothesis
about one particular accumulator is useless for another.

The fix is to prove something **more general**, so that the induction
hypothesis is general too:

1. Say what `itrev` does for *every* accumulator.
2. Tell `induction` not to fix that argument, using `generalizing`.

```lean
theorem itrev_eq {α : Type} (xs acc : List α) : itrev xs acc = rev xs ++ acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp [itrev, rev, ih]
```

With `generalizing acc`, the hypothesis is `ih : ∀ acc, itrev xs acc = rev xs ++ acc`,
so it applies to the accumulator `x :: acc` that the recursive call uses.
(Try deleting `generalizing acc`, and look at the hypothesis in the
infoview.) The original statement is now a special case:

```lean
theorem itrev_nil {α : Type} (xs : List α) : itrev xs [] = rev xs := by
  simpa using itrev_eq xs []
```

`simpa using t` simplifies both the goal and the type of `t`, then closes the
goal with `t`. Here it cleans up the `++ []`.

**The general rule:** when a function's recursive call changes an argument
(an accumulator, a stack, the rest of the code), state the theorem for every
value of that argument, and generalize over it. Finding the right general
statement is often the main difficulty of the proof. Once it's right, the
proof is short.

## `Option` for operations that can fail

`Option α` has two constructors: `some a` (it worked, here's the value) and
`none` (it failed). A function on lists can use a catch-all pattern for every
shape it doesn't handle:

```lean
def swap {α : Type} : List α → Option (List α)
  | a :: b :: rest => some (b :: a :: rest)
  | _ => none

#eval swap [1, 2, 3]   -- some [2, 1, 3]
#eval swap [1]         -- none
```

Lean tries the patterns in order, so `_` catches every list shorter than two.

To run one fallible step after another, use `Option.bind`: `o.bind f` is `f a`
if `o` is `some a`, and `none` if `o` is `none`.

```lean
#eval (swap [1, 2, 3]).bind swap   -- some [1, 2, 3]
#eval (swap [1]).bind swap         -- none
```

`simp` knows both facts (`(some a).bind f = f a` and `none.bind f = none`).

## Case analysis on the shape of a list

When a definition matches on "at least two elements", a proof about it needs
the same three shapes: empty, one element, two or more. Here are two ways to
get them.

```lean
theorem swap_ok {α : Type} (xs : List α) (h : 2 ≤ xs.length) :
    ∃ ys, swap xs = some ys ∧ ys.length = xs.length := by
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · simp at h
  · simp at h
  · exact ⟨b :: a :: rest, rfl, by simp⟩
```

`rcases` takes a nested pattern: `_ | ⟨a, …⟩` means "empty, or `a` followed by
…", and the inner `_ | ⟨b, rest⟩` splits the tail the same way. You get one
goal per shape, which the `·` bullets handle in order.

You can also use `match` in tactic mode, with patterns that look like the
definition's:

```lean
theorem swap_ok' {α : Type} (xs : List α) (h : 2 ≤ xs.length) :
    ∃ ys, swap xs = some ys ∧ ys.length = xs.length := by
  match xs with
  | [] | [_] => simp at h
  | a :: b :: rest => exact ⟨b :: a :: rest, rfl, by simp⟩
```

In the short cases, `h` says `2 ≤ 0` or `2 ≤ 1`. `simp at h` reduces it to
`False`, which closes the goal.

## Existentials

**Proving** `∃ x, P x` means giving a witness and a proof that it works. The
anonymous constructor `⟨_, _⟩` builds the pair. For `∃ ys, A ∧ B`, it can be
flattened to `⟨witness, proof of A, proof of B⟩`, as in `swap_ok` above.

**Using** a hypothesis `h : ∃ x, P x` means taking it apart. `obtain` names the
witness and the proof:

```lean
theorem mod_two_of_double (n : Nat) (h : ∃ k, n = 2 * k) : n % 2 = 0 := by
  obtain ⟨k, hk⟩ := h
  omega
```

After `obtain`, you have `k : Nat` and `hk : n = 2 * k`. You can't name *which*
`k` it is, only that there is one, and that's all the proof needs.

An existential is often what an induction hypothesis gives you. Combined with
`generalizing`, it lets you say "for every starting state, there is a final
state such that …".

## Reading

- *Concrete Semantics*, §2.4 (the `itrev` example and generalization) and
  §3.3 (a stack machine and compiler, with the same theorem as your homework).
- Xavier Leroy, *Mechanized Semantics* lectures, "Compiling IMP to a virtual
  machine". Free slides online; read the part on compiling expressions.
