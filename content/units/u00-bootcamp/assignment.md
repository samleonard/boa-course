# Assignment 0: Your project, lists and trees

## Part A: Create your project

1. Create a library project **outside** this course repository, in a
   directory of your choosing:
   ```
   mkdir boa-project && cd boa-project
   lake init boa lib
   git init
   ```
   The name `boa` matters: it makes the root module `Boa`. The directory name
   doesn't.
   You should have a library whose root module is `Boa` (the file
   `Boa.lean`). Every assignment's grader starts with `import Boa`, so
   `Boa.lean` must import all of your other modules.
2. Make sure `lake build` succeeds, then commit.
3. Open **Settings** on this site and enter the path to the project.

## Part B: Warm-up exercises

Put this work in a new module, `Boa/Warmup.lean`, inside
`namespace Boa.Warmup`, and add `import Boa.Warmup` to `Boa.lean`.

**Rules:** write every function yourself by pattern matching. Don't call
`List.append`, `++`, `List.reverse` or `List.length`, and don't use library
lemmas about them.

### Required interface

Your project must provide these declarations with exactly these names and
types. The proofs (the parts written `sorry` here) are up to you. You may add
any helper definitions and lemmas you like.

```lean
namespace Boa.Warmup

def hello : String := "Hello, Boa!"

-- [study]
def app {α : Type} : List α → List α → List α := sorry
-- [study]
def rev {α : Type} : List α → List α := sorry
-- [study]
def len {α : Type} : List α → Nat := sorry

-- [study]
theorem len_app {α : Type} (xs ys : List α) :
    len (app xs ys) = len xs + len ys := sorry

-- [study]
theorem rev_rev {α : Type} (xs : List α) : rev (rev xs) = xs := sorry

-- [study]
inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (x : α) (r : Tree α)

-- [study]
def mirror {α : Type} : Tree α → Tree α := sorry   -- swap left and right everywhere
-- [study]
def size {α : Type} : Tree α → Nat := sorry        -- number of `node`s

-- [study]
theorem mirror_mirror {α : Type} (t : Tree α) : mirror (mirror t) = t := sorry
-- [study]
theorem size_mirror {α : Type} (t : Tree α) : size (mirror t) = size t := sorry

end Boa.Warmup
```

### Problems

| Problem | Difficulty | Requirement |
|---|---|---|
| P1 | ★ | `hello` exists. This checks that your project builds and submits |
| P2 | ★ | `app`, `rev` and `len` compute the right answers on test inputs |
| P3 | ★ | Prove `len_app` |
| P4 | ★★ | Prove `rev_rev` |
| P5 | ★ | `mirror` and `size` are correct on test inputs, and you've proved `mirror_mirror` and `size_mirror` |

**Hint for P4.** Induction on `xs` gets stuck. Ask what you'd need to know
about `rev (app xs ys)`. You'll likely want two or three helper lemmas about
`app` first.

## Submitting

Commit, then click **Submit HEAD** below. A problem passes when Lean accepts
it and no proof it relies on uses `sorry`.
