# Lecture 3: Functions as data, free variables and substitution

This unit adds no new Boa syntax. It builds the tools that every later unit
needs for variables. In Unit 6, assignment `x := e` changes the store. In Unit
11, Hoare logic's rule for assignment is a substitution.

## Updating a function

An environment is a function, so "changing" one means building a new function
that answers differently for one input and asks the old function about the
rest. Here's the idea on sets of numbers, represented as functions to `Bool`:

```lean
abbrev NatSet := Nat → Bool

def empty : NatSet := fun _ => false

def mark (s : NatSet) (n : Nat) : NatSet :=
  fun m => if m = n then true else s m

#eval mark (mark empty 3) 5 4   -- false
#eval mark (mark empty 3) 5 3   -- true
```

### Reasoning about `if`

When the condition is something `simp` can decide, give it the fact:

```lean
theorem mark_mem (s : NatSet) (n : Nat) : mark s n n = true := by
  simp [mark]                  -- the condition is n = n, which simp knows

theorem mark_keep (s : NatSet) (n m : Nat) (h : m ≠ n) : mark s n m = s m := by
  simp [mark, h]               -- h tells simp the condition is false
```

When you *don't* know whether the condition holds, split on it with
`by_cases`. It gives you two goals, one with `h : P` and one with `h : ¬P`:

```lean
theorem mark_eq (s : NatSet) (n m : Nat) : mark s n m = (m == n || s m) := by
  by_cases h : m = n
  · simp [mark, h]
  · simp [mark, h]
```

Both branches are the same, so this is often written as
`by_cases h : m = n <;> simp [mark, h]`. (`split` works too, if the `if` is
already in the goal. `by_cases` works for any proposition, whether or not
it's in the goal yet.)

### Equality of functions: `funext`

Two functions are equal when they give equal results on every input. This is
**function extensionality**, and the tactic `funext x` turns a goal `f = g`
into `f x = g x` for an arbitrary `x`:

```lean
theorem double_eq : (fun n : Nat => n + n) = (fun n => 2 * n) := by
  funext n
  omega
```

The usual pattern for proving two updated functions equal is: `funext`, then
`by_cases` on whether the input is one of the updated points, then `simp` in
each case.

To go the other way, from `h : f = g` to `f a = g a`, use `congrFun h a`:

```lean
theorem mark_empty_ne (n : Nat) : mark empty n ≠ empty := by
  intro h
  have h' := congrFun h n      -- h' : mark empty n n = empty n
  simp [mark, empty] at h'
```

## `≠` is a function into `False`

`a ≠ b` means `a = b → False`. So:

- **to prove** `a ≠ b`, `intro h` to assume `h : a = b`, then derive `False`;
- **to use** `h : a ≠ b`, apply it to a proof of `a = b`. `exact h rfl` works
  once the two sides are literally the same, and `apply h` turns the goal into
  `a = b`.

```lean
theorem ne_example (a b : Nat) (h : a ≠ b) (hb : b = 3) : a ≠ 3 := by
  intro ha                     -- ha : a = 3, goal: False
  apply h                      -- goal: a = b
  rw [ha, hb]
```

`subst h`, given `h : a = b` where one side is a variable, replaces that
variable everywhere and removes it. It often tidies a proof like the one above.

## Membership and bounded quantifiers

`x ∈ xs` is a proposition: `x` occurs in the list `xs`. `∀ x ∈ xs, P x` is
short for `∀ x, x ∈ xs → P x`, so it's a function taking an element and a
membership proof. `simp` knows how membership works on list operations
(`x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys`, `x ∈ [y] ↔ x = y`, `x ∈ [] ↔ False`), so
membership facts are usually one `simp` away:

```lean
theorem pos_left (xs ys : List Int) (h : ∀ x ∈ xs ++ ys, 0 < x) : ∀ x ∈ xs, 0 < x := by
  intro x hx
  exact h x (by simp [hx])     -- x ∈ xs ++ ys, from hx : x ∈ xs
```

## `↔`

`P ↔ Q` is a pair of implications. To prove one:

- `constructor` splits it into `P → Q` and `Q → P`;
- `simp` can often prove both directions at once, since it rewrites with `↔`
  lemmas as if they were equations.

To use `h : P ↔ Q`, take `h.mp : P → Q` or `h.mpr : Q → P`, or rewrite with it
(`rw [h]`, `simp [h]`).

```lean
theorem pos_append (xs ys : List Int) :
    (∀ x ∈ xs ++ ys, 0 < x) ↔ (∀ x ∈ xs, 0 < x) ∧ (∀ x ∈ ys, 0 < x) := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (by simp [hx]), fun x hx => h x (by simp [hx])⟩
  · intro ⟨h₁, h₂⟩ x hx
    simp at hx                 -- hx : x ∈ xs ∨ x ∈ ys
    cases hx with
    | inl hx => exact h₁ x hx
    | inr hx => exact h₂ x hx
```

Or, all at once, `simp [or_imp, forall_and]`. These are the two lemmas that
split "for all x in either list" into "for all x in each list". They're worth
knowing, because the same shape comes up whenever a hypothesis quantifies over
the variables of `a` and `b` combined.

## Free variables and substitution

The **free variables** of an expression are the variables it mentions. An
expression's value can only depend on the environment at those names. That's
obvious, but it needs a proof, and the proof is the template for many "only
the relevant part matters" theorems later.

**Substitution** `e[x := e']` replaces every occurrence of the variable `x` in
`e` by the expression `e'`. For example, `(x * x + y)[x := z + 1]` is
`(z + 1) * (z + 1) + y`. The **substitution lemma** relates the syntactic
operation to the semantic one:

> evaluating `e[x := e']` in `env` gives the same result as evaluating `e` in
> `env` with `x` updated to the value of `e'`.

Substitution changes the *program*. Updating changes the *environment*. The
lemma says they agree. Hoare logic's assignment rule, `{P[x := e]} x := e {P}`,
is this lemma applied to assertions instead of expressions. (In Unit 11,
assertions will be Lean predicates rather than Boa expressions, so you'll use
the semantic side, updating the store, directly. This lemma is what says the
two forms of the rule agree.)

(Boa expressions have no binders: nothing like `let` or `lambda` introduces a
new variable. That's why substitution here is so simple. In languages with
binders, substitution must avoid "capturing" variables, and it's notoriously
fiddly.)

## Reading

- *Concrete Semantics*, §3.1: the exercises on substitution and on "`aval`
  only depends on the variables in the expression" are this unit.
- *Software Foundations*, Vol. 1, "Maps": total maps and `t_update`, with the
  same lemmas as P1 and P2 here.
