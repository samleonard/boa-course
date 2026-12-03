# Lecture 1: Syntax, evaluation, and correct transformations

The examples below use a small language of **boolean** expressions. Your
homework applies the same ideas to Boa's arithmetic expressions.

## Syntax is an inductive type

A program is a tree. Each constructor is one kind of node, and its arguments
are the node's children:

```lean
inductive BExpr where
  | tt
  | ff
  | var (x : String)
  | not (b : BExpr)
  | and (a b : BExpr)
  deriving Repr, DecidableEq
```

`deriving Repr` lets `#eval` print expressions. `deriving DecidableEq` lets you
compare them with `==`, which is useful in tests.

## Meaning is a recursive function

Variables get their values from an **environment**, which is just a function
from names to values:

```lean
abbrev BEnv := String → Bool

def eval (env : BEnv) : BExpr → Bool
  | .tt => true
  | .ff => false
  | .var x => env x
  | .not b => !eval env b
  | .and a b => eval env a && eval env b
```

One equation per constructor, with recursion on the children. This style is
called a **denotational** or **compositional** semantics: the meaning of a
node is built from the meanings of its parts.

Test as you go:

```lean
def env1 : BEnv := fun x => x == "p"

#eval eval env1 (.and (.var "p") (.not (.var "q")))     -- true
#guard eval env1 (.and (.var "p") (.var "q")) == false  -- error if false
```

## Transformations and their correctness theorem

A compiler pass or optimizer is a function `BExpr → BExpr`. Its correctness
theorem always has the same shape: **evaluating the output gives the same
result as evaluating the input, in every environment.**

### Technique 1: smart constructors

A smart constructor builds a node while simplifying the obvious cases. Prove
**one lemma** about what it means, then use that lemma everywhere:

```lean
def mkNot : BExpr → BExpr
  | .tt => .ff
  | .ff => .tt
  | .not b => b
  | b => .not b

theorem eval_mkNot (env : BEnv) (b : BExpr) : eval env (mkNot b) = !eval env b := by
  unfold mkNot
  split <;> simp [eval]

def cleanup : BExpr → BExpr
  | .not b => mkNot (cleanup b)
  | .and a b => .and (cleanup a) (cleanup b)
  | b => b

theorem eval_cleanup (env : BEnv) (b : BExpr) : eval env (cleanup b) = eval env b := by
  induction b with
  | tt => rfl
  | ff => rfl
  | var x => rfl
  | not b ih => simp [cleanup, eval_mkNot, ih, eval]
  | and a b iha ihb => simp [cleanup, iha, ihb, eval]
```

Some things to notice:

- **The induction mirrors the syntax.** `induction b` gives one case per
  constructor and one hypothesis per child: `and` gets both `iha` and `ihb`.
- **`split`** splits a goal containing a `match` (or `if`) into one goal per
  branch. `t <;> s` runs `s` on every goal that `t` produces.
- **`simp [f, h, …]`** unfolds the definitions and uses the lemmas you list.
  Listing `eval_mkNot` means `simp` never has to look inside `mkNot`.

### Technique 2: `split` on a match over a recursive result

Sometimes the function matches on the result of its own recursive call:

```lean
def stripNot : BExpr → BExpr
  | .not b =>
    match stripNot b with
    | .not b' => b'
    | b' => .not b'
  | b => b

theorem eval_stripNot (env : BEnv) (b : BExpr) : eval env (stripNot b) = eval env b := by
  induction b with
  | not b ih =>
    simp only [stripNot]
    split
    -- goal 1 has  h : stripNot b = .not b'   (plus ih)
    -- goal 2 has  h : the "otherwise" case    (plus ih)
    all_goals simp_all [eval]
  | _ => rfl
```

After `split`, each goal has a hypothesis recording *which* branch was taken.
`simp_all` rewrites with all the hypotheses at once, including that one and
`ih`. When this gets messy, go back to Technique 1: pull the `match` out into
a smart constructor and prove its lemma separately.

## Reading

- *Concrete Semantics*, §3.1 (arithmetic expressions with variables and
  constant folding). Its Isabelle proofs have the same shape as yours.
- *Software Foundations*, Vol. 1, "Imp", up to and including the optimization
  `optimize_0plus` and its proof.
