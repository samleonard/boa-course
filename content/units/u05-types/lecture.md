# Lecture 5: Static types

Unit 4's evaluator checks types **while it runs**: `true + 1` gets as far as
the `+` before it fails with `typeError`. A type checker looks at the
expression **before** running it and rejects `true + 1` outright. This unit
builds one for Boa (LANGUAGE.md §5) and proves the guarantee it gives: a
well-typed expression never produces `typeError`.

The examples use a small spreadsheet formula language, with numbers and text:

```lean
inductive Kind where
  | num | text
  deriving Repr, DecidableEq

inductive Cell where
  | num (n : Nat)
  | text (s : String)
  deriving Repr, DecidableEq

def Cell.kind : Cell → Kind
  | .num _ => .num
  | .text _ => .text

inductive Formula where
  | const (c : Cell)
  | ref (name : String)          -- another cell's value
  | add (a b : Formula)          -- numbers only
  | concat (a b : Formula)       -- text only
  | len (a : Formula)            -- text in, number out
  deriving Repr
```

A **context** says what kind of value each name holds, like Boa's
`Ctx := Ident → Option Ty`:

```lean
abbrev Layout := String → Option Kind

def Γ₀ : Layout := fun x =>
  if x = "price" then some .num else if x = "label" then some .text else none
```

## Typing as an inductive predicate

Typing rules are usually written as inference rules: premises above the
line, conclusion below.

```
  Γ ⊢ a : num    Γ ⊢ b : num               Γ ⊢ a : text
  ──────────────────────────               ──────────────
     Γ ⊢ add a b : num                     Γ ⊢ len a : num
```

Each rule becomes one constructor of an inductive **predicate**: a type
family in `Prop`, indexed by the formula and the kind.

```lean
inductive Typed (Γ : Layout) : Formula → Kind → Prop where
  | const (c : Cell) : Typed Γ (.const c) c.kind
  | ref (x : String) (k : Kind) : Γ x = some k → Typed Γ (.ref x) k
  | add (a b : Formula) : Typed Γ a .num → Typed Γ b .num → Typed Γ (.add a b) .num
  | concat (a b : Formula) : Typed Γ a .text → Typed Γ b .text → Typed Γ (.concat a b) .text
  | len (a : Formula) : Typed Γ a .text → Typed Γ (.len a) .num
```

A proof of `Typed Γ f k` is a **derivation**: a tree of rule uses, with one
node per subformula. You can build one by hand:

```lean
example : Typed Γ₀ (.add (.ref "price") (.len (.ref "label"))) .num :=
  .add _ _ (.ref "price" .num rfl) (.len _ (.ref "label" .text rfl))
```

There's no constructor that could conclude `Typed Γ (.len (.const (.num 3))) k`,
so that formula has no type. Nothing has to say so explicitly. A predicate
holds only when some derivation proves it.

## `cases` on a derivation

If you have `h : Typed Γ (.len a) k`, only one constructor could have built
it, the `len` rule. `cases h` works that out, and it gives you the rule's
premises and fixes `k`:

```lean
theorem len_inv {Γ : Layout} {a : Formula} {k : Kind} (h : Typed Γ (.len a) k) :
    k = .num ∧ Typed Γ a .text := by
  cases h with
  | len _ ha => exact ⟨rfl, ha⟩
```

This is called **inversion**: reading a rule backwards, from conclusion to
premises. It's also how you show that something is *not* typable. Assume it
is, and keep inverting until no rule fits:

```lean
example : ¬ Typed Γ₀ (.len (.ref "price")) .num := by
  intro h
  cases h with
  | len _ ha =>
    cases ha with
    | ref _ _ hx => simp [Γ₀] at hx   -- hx : Γ₀ "price" = some .text
```

Inversion pays off when the formula has a known shape, so that only one rule
fits. On `h : Typed Γ f k` with `f` a variable, `cases h` gives you one goal
per rule but no induction hypotheses. When you need those, use induction.

## Typing as a function

A predicate is easy to read and to reason about, but you can't run it. A
**checker** is a function that computes the type, or `none`:

```lean
def infer (Γ : Layout) : Formula → Option Kind
  | .const c => some c.kind
  | .ref x => Γ x
  | .add a b =>
    match infer Γ a, infer Γ b with
    | some .num, some .num => some .num
    | _, _ => none
  | .concat a b =>
    match infer Γ a, infer Γ b with
    | some .text, some .text => some .text
    | _, _ => none
  | .len a =>
    match infer Γ a with
    | some .text => some .num
    | _ => none

#eval infer Γ₀ (.add (.ref "price") (.len (.ref "label")))   -- some Kind.num
#eval infer Γ₀ (.len (.ref "price"))                         -- none
```

Now there are two definitions of "well-typed", and they had better agree.

**Soundness:** whatever the checker accepts, the rules allow. The hypothesis
is about `infer`, a function defined by recursion on the formula, so this
goes by induction on the formula. `split at h` takes apart the `match` inside
`infer`, and the branch that returns `none` contradicts `h`:

```lean
theorem infer_sound (Γ : Layout) (f : Formula) (k : Kind) (h : infer Γ f = some k) :
    Typed Γ f k := by
  induction f generalizing k with
  | const c => simp [infer] at h; subst h; exact .const c
  | ref x => exact .ref x k h
  | add a b iha ihb =>
    simp only [infer] at h
    split at h
    · next ha hb => cases h; exact .add a b (iha _ ha) (ihb _ hb)
    · cases h
  | concat a b iha ihb =>
    simp only [infer] at h
    split at h
    · next ha hb => cases h; exact .concat a b (iha _ ha) (ihb _ hb)
    · cases h
  | len a ih =>
    simp only [infer] at h
    split at h
    · next ha => cases h; exact .len a (ih _ ha)
    · cases h
```

`generalizing k` matters: the induction hypothesis for `a` has to work for
whatever kind `infer Γ a` returns, not the `k` of the whole formula.

**Completeness:** whatever the rules allow, the checker accepts. Now the
hypothesis is a derivation, so the natural induction is **on the derivation**,
called rule induction. There's one case per rule, and each case gets
induction hypotheses for that rule's premises:

```lean
theorem infer_complete (Γ : Layout) (f : Formula) (k : Kind) (h : Typed Γ f k) :
    infer Γ f = some k := by
  induction h with
  | const c => rfl
  | ref x k hx => exact hx
  | add a b _ _ iha ihb => simp [infer, iha, ihb]
  | concat a b _ _ iha ihb => simp [infer, iha, ihb]
  | len a _ ih => simp [infer, ih]
```

Rule of thumb: induct on whatever your hypothesis is about. A hypothesis about
a function suggests induction on that function's argument. A hypothesis that's
a derivation suggests rule induction.

The tool needs only soundness. It runs the checker and then relies on the
predicate, so that the theorems about well-typed programs apply.

## `Decidable`: letting `decide` use the checker

With soundness and completeness, `infer` decides `Typed`. Packaging that as a
`Decidable` instance lets `decide` prove typing facts by running the checker:

```lean
instance (Γ : Layout) (f : Formula) (k : Kind) : Decidable (Typed Γ f k) :=
  if h : infer Γ f = some k then .isTrue (infer_sound Γ f k h)
  else .isFalse (fun ht => h (infer_complete Γ f k ht))

example : Typed Γ₀ (.add (.ref "price") (.len (.ref "label"))) .num := by decide
example : ¬ Typed Γ₀ (.len (.ref "price")) .num := by decide
```

`if h : c then … else …` is the **dependent** `if`: each branch gets a proof
of `c` or `¬ c`, which `.isTrue` and `.isFalse` need.

## Type soundness

Here's a run-time evaluator for formulas. A wrong kind is an error:

```lean
inductive SheetError where
  | kindMismatch
  deriving Repr, DecidableEq

abbrev Sheet := String → Cell

def eval (s : Sheet) : Formula → Except SheetError Cell
  | .const c => .ok c
  | .ref x => .ok (s x)
  | .add a b => do
    match ← eval s a, ← eval s b with
    | .num m, .num n => return .num (m + n)
    | _, _ => throw .kindMismatch
  | .concat a b => do
    match ← eval s a, ← eval s b with
    | .text t, .text u => return .text (t ++ u)
    | _, _ => throw .kindMismatch
  | .len a => do
    match ← eval s a with
    | .text t => return .num t.length
    | _ => throw .kindMismatch
```

The checker only knows the layout, so the guarantee needs the sheet to match
it:

```lean
def SheetOk (Γ : Layout) (s : Sheet) : Prop := ∀ x k, Γ x = some k → (s x).kind = k
```

**Type soundness** connects the two: a well-typed formula, evaluated in a
sheet that matches the layout, succeeds with a value of the predicted kind.
The proof goes by rule induction. In each case, the induction hypotheses say
the subformulas produced values of the right kind. A small lemma turns "has
kind `num`" into "is `.num n` for some `n`", and then `eval` computes:

```lean
theorem Cell.kind_num {c : Cell} (h : c.kind = .num) : ∃ n, c = .num n := by
  cases c <;> simp_all [Cell.kind]

theorem Cell.kind_text {c : Cell} (h : c.kind = .text) : ∃ t, c = .text t := by
  cases c <;> simp_all [Cell.kind]

theorem eval_typed (Γ : Layout) (s : Sheet) (f : Formula) (k : Kind)
    (h : Typed Γ f k) (hs : SheetOk Γ s) :
    ∃ c, eval s f = .ok c ∧ c.kind = k := by
  induction h with
  | const c => exact ⟨c, rfl, rfl⟩
  | ref x k hx => exact ⟨s x, rfl, hs x k hx⟩
  | add a b _ _ iha ihb =>
    obtain ⟨ca, ha, hka⟩ := iha
    obtain ⟨cb, hb, hkb⟩ := ihb
    obtain ⟨m, rfl⟩ := Cell.kind_num hka
    obtain ⟨n, rfl⟩ := Cell.kind_num hkb
    exact ⟨.num (m + n), by simp [eval, ha, hb, bind, Except.bind, pure, Except.pure], rfl⟩
  | concat a b _ _ iha ihb =>
    obtain ⟨ca, ha, hka⟩ := iha
    obtain ⟨cb, hb, hkb⟩ := ihb
    obtain ⟨t, rfl⟩ := Cell.kind_text hka
    obtain ⟨u, rfl⟩ := Cell.kind_text hkb
    exact ⟨.text (t ++ u), by simp [eval, ha, hb, bind, Except.bind, pure, Except.pure], rfl⟩
  | len a _ ih =>
    obtain ⟨ca, ha, hka⟩ := ih
    obtain ⟨t, rfl⟩ := Cell.kind_text hka
    exact ⟨.num t.length, by simp [eval, ha, bind, Except.bind, pure, Except.pure], rfl⟩
```

`obtain ⟨n, rfl⟩ := …` unpacks the existential and substitutes `.num n` for
`ca` everywhere, so `eval`'s `match` can see the constructor.

Formulas can only fail with a kind mismatch, so here soundness says they
**always** succeed. Boa expressions can also fail with `divByZero`, which no
type checker can rule out. So Boa's version makes two separate claims: the
result is never `typeError`, and if there is a value, it has the predicted
type. Errors that aren't type errors pass through, and the proof has to
follow them.

## Optimizations and types

`eval_simplify` says the optimizer keeps an expression's **meaning**. That
doesn't mean it keeps its **type**: a rewrite can preserve every evaluation
and still produce an expression the checker rejects. The tool type-checks
the source but compiles the optimized code, and compiler correctness
(Unit 10) assumes well-typed input. So type preservation is a separate
theorem. When a constant is folded, its type comes from running the
operator, so the key fact is about operators: applied to values of the
types an operator expects, it either fails with something other than a type
error, or gives a value of the type it promises.

## Reading

- *Concrete Semantics*, ch. 9 ("Types").
- *Software Foundations*, vol. 2 (PLF), "Types" and "Typechecking".
- *Theorem Proving in Lean 4*, "Inductive Types" → "Inductive Families", and
  "Type Classes" → "Decidable Propositions".
