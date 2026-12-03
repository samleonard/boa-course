# Lecture 0: Lean as a programming language and a proof assistant

## Setup

1. Install **elan**, Lean's version manager. On macOS or Linux:
   `curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh`.
   On Windows, follow the instructions at https://github.com/leanprover/elan.
2. Install **VS Code** and the **Lean 4** extension. The *infoview* panel
   shows the proof state at your cursor. Keep it open at all times.
3. Check that it works: `lake --version`.

## Ideas for this unit

**Data** is defined with `inductive`, and **functions** by pattern matching
and structural recursion:

```lean
inductive Color where
  | red | green | blue

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red

def double : Nat → Nat
  | 0 => 0
  | n + 1 => double n + 2

#eval double 21   -- 42
```

**Theorems are definitions whose type is a proposition.** A proof is a term
of that type, usually built with tactics:

```lean
theorem double_eq (n : Nat) : double n = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [double, ih]; omega
```

**The tactics you'll use most:**

| Tactic | What it does |
|--------|--------------|
| `rfl` | Closes goals that are true by computation |
| `simp [f, h]` | Rewrites with lemmas and unfolds `f` |
| `rw [h]` | Rewrites with an equation, exactly once |
| `induction x with ...` | Structural induction, one case per constructor |
| `cases x` | Case analysis without an induction hypothesis |
| `omega` | Closes linear arithmetic goals over `Nat` and `Int` |
| `exact e` / `apply f` | Supplies a proof term, or reasons backward from a lemma |
| `intro x` | Moves a `∀` or `→` into the context |

**When a proof gets stuck:** look at the goal in the infoview, and ask what
smaller fact would make it easy. Prove that fact first as its own `theorem`.
Most of this course comes down to finding the right helper lemma.

## Reading

- *Functional Programming in Lean*: "Getting to Know Lean", and the interlude
  "Propositions, Proofs, and Indexing".
- *Theorem Proving in Lean 4*: "Propositions and Proofs", "Tactics" and
  "Inductive Types".
