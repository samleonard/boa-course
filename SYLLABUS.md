# Verified Language Implementation in Lean 4

_A one-semester course in mechanized semantics and software verification._

## Course description

We build one small programming language, **Boa** (specified in
[LANGUAGE.md](LANGUAGE.md)), one feature at a time. For each feature we write an
interpreter or compiler in Lean and prove things about it. By the end of the
course we will have:

- a type checker that provably rules out type errors,
- an interpreter and three equivalent formal semantics (fuel-based, big-step
  and small-step),
- a compiler to a stack machine with a correctness proof,
- an optimizer that provably preserves program behaviour,
- a Hoare logic and a verification-condition generator: a tiny Dafny that
  proves programs free of runtime errors and correct with respect to their
  specifications.

### How the course is organized

Each unit makes one guarantee stronger:

> Units 1–4 say what programs **mean**. Unit 5 rules out **type errors**.
> Units 6–9 pin down **execution**, including loops that never end. Unit 10
> proves the **compiler** preserves meaning. Units 11–12 rule out the remaining
> runtime errors (`divByZero`, `assertFail`) and prove **functional
> correctness**.

### Learning outcomes

By the end of the course you should be able to:

1. Model a language's syntax with inductive types and its semantics with
   functions _or_ inductive relations, and choose between them.
2. Write and prove compiler and optimizer correctness theorems, including
   finding the generalized statement that makes the induction work.
3. Reason about non-termination using fuel, relational semantics and
   small-step execution.
4. Prove type soundness.
5. Verify imperative programs with Hoare logic and loop invariants, and build a
   sound tool that automates it.
6. Use Lean 4 fluently: pattern matching, structural and well-founded
   recursion, induction on data and on derivations, monads, `simp`, `omega`,
   `grind`, and basic syntax extensions.

### Prerequisites

You should be comfortable programming in some language. You don't need any
prior Lean or proof-assistant experience; Unit 0 covers it. Some exposure to
proofs by induction helps.

---

## How we'll work

- **Two repositories.** This repository is the course: lectures, assignments,
  autograders and a local website (see [PLATFORM.md](PLATFORM.md)). Your
  implementation of Boa lives in a **separate project** that you build up all
  semester, changing it as each unit adds features. You submit homework by
  submitting a snapshot (a commit) of that project through the local site.
- **Per-unit material.**
  - **Lecture:** short notes on the new ideas and techniques, with pointers to
    the readings. Worked examples never solve the homework for you.
  - **Assignment:** the problems, rated ★ (routine), ★★ (needs an idea) and
    ★★★ (challenge), plus the **required interface**: the names and exact
    theorem statements your project must provide so the autograder can find
    them.
- **Grading.** Each problem is pass/fail. The autograder builds your snapshot
  and checks that each required theorem exists with exactly the stated type,
  that its proof doesn't use `sorry`, and that your definitions behave
  correctly on test inputs. Written feedback on proof style and design is
  available on request.
- **Roles.** The course is designed to be taken with an AI assistant (for
  example Claude Code) acting as instructor: explaining ideas, giving hints and
  reviewing submissions. You can also work through it alone. Either way, you
  write the project. If you use an assistant, ask for hints in steps ("nudge",
  then "bigger hint", then "show me") rather than for whole solutions.
- **Dependencies.** We use core Lean 4 plus its standard library and
  `Plausible` (property-based testing), but not Mathlib. That keeps builds fast
  and makes you build things yourself. We'll reconsider in Unit 12 if nonlinear
  arithmetic in verification conditions needs Mathlib's `nlinarith`.

---

## Schedule

### Unit 0: Orientation and Lean bootcamp _(2 weeks)_

- **Topics:** installing elan, Lake and VS Code, and using the infoview. Lean as
  a functional language: `inductive`, `structure`, pattern matching, structural
  recursion, `#eval`. Propositions as types. Core tactics: `intro`, `exact`,
  `apply`, `rfl`, `rw`, `simp`, `cases`, `induction`, `omega`.
- **Exercises:** create your project (a Lake project with a `Boa` library,
  on the course's Lean version) and submit it once to check the submission
  pipeline end to end. Then: list functions (`append`, `reverse`, `length`); prove
  `reverse (reverse l) = l`; binary trees with `mirror (mirror t) = t` and
  `size (mirror t) = size t`.
- **Reading:** _Functional Programming in Lean_, "Getting to Know Lean" and the
  interlude on propositions and proofs. _Theorem Proving in Lean 4_,
  "Propositions and Proofs", "Tactics" and "Inductive Types".

### Unit 1: Arithmetic expressions

- **Language:** Boa-Arith, with int literals, variables, `+ - *` and unary
  `-`. Variables get their values from an environment `String → Int`.
- **Topics:** abstract syntax as an inductive type; an evaluator as a recursive
  function; `deriving Repr, DecidableEq`; structural induction on syntax
  trees; smart constructors; `split` on `match`.
- **Exercises:**
  - ★ `eval` agrees with hand-computed examples.
  - ★★ A constant folder `fold : Expr → Expr`, and a proof that
    `eval env (fold e) = eval env e`.
  - ★★ Closed expressions (no variables) fold to a single literal.
  - ★★ Algebraic simplifications (`e + 0 → e`, `e * 1 → e`, `e * 0 → 0`, …),
    proven correct.
- **Reading:** _Concrete Semantics_ §3.1; _Software Foundations_ (LF), "Imp",
  first half.

### Unit 2: A stack machine and the first compiler

- **Language:** Boa-Arith, compiled to the mini-BVM (`push load add sub mul neg`).
- **Topics:** an instruction set and `exec`; `Option` for failure; `compile`;
  why the obvious theorem can't be proved by induction directly, and how
  generalizing over the rest of the code and the stack fixes it; lemmas about
  `exec` over `++`; existentials; a static check and its soundness.
- **Exercises:**
  - ★★ `exec env (compile e ++ is) s = exec env is (eval env e :: s)`, and
    the corollary `exec env (compile e) [] = some [eval env e]`.
  - ★★ `exec` over `++` is `Option.bind`.
  - ★★ A static stack-height check, and a proof that compiled code passes it.
  - ★★★ The check is sound: code that passes it never underflows.
- **Reading:** _Concrete Semantics_ §2.4 and §3.3; Leroy, _Mechanized
  Semantics_ lectures, "Compiling IMP to a virtual machine".

### Unit 3: Stores, free variables and substitution

- **Language:** Boa-Arith (no new syntax).
- **Topics:** updating a store; `update` and its two key lemmas; function
  extensionality (`funext`); `by_cases`; `≠`, `↔` and list membership; free
  variables; substitution.
- **Exercises:**
  - ★ `update_same` and `update_other`.
  - ★★ Equations between stores: shadowing, swapping updates to different
    variables, and writing back a variable's own value.
  - ★ `fv`, and `closed e = true ↔ fv e = []`.
  - ★★ If two stores agree on `fv e`, then `eval` gives the same result in
    both.
  - ★★ **Substitution lemma:**
    `eval env (subst x e' e) = eval (update env x (eval env e')) e`. Hoare
    logic's assignment rule (Unit 11) rests on this.
- **Reading:** _Concrete Semantics_ §3.1 (variables and substitution);
  _Software Foundations_ Vol. 1, "Maps".

### Unit 4: Values, booleans and runtime errors

- **Language:** Boa-Expr, the full expression language: `Val`, booleans,
  `/ %`, comparisons, and short-circuiting `and or not`.
- **Topics:** `Except` and `do`-notation; reasoning about monadic code
  (`simp` with `bind` lemmas, `split`); floor division and why it differs from
  Lean's default `/`; evaluation order and how errors propagate;
  counterexamples.
- **Exercises:**
  - ★ Operators, with floor-division test cases that match Python
    (`-7 / 2 = -4`, `7 % -2 = -1`, and so on).
  - ★ Short-circuiting: `eval σ (and (lit false) e) = ok (bool false)` for
    _every_ `e`, including ones that would raise an error.
  - ★★ Find counterexamples to `not (not e) = e` and `e * 0 = 0`, then prove
    versions with a hypothesis that makes them true. The first motivates
    Unit 5; the second is Unit 1's `simplify` rule breaking.
  - ★★ Constant folding that preserves errors. Folding `1 / 0` to anything is
    a bug.
- **Reading:** _Functional Programming in Lean_, "Monads"; _Concrete
  Semantics_ §3.2.

### Unit 5: Static types

- **Language:** Boa-Expr with a type checker.
- **Topics:** typing as an **inductive predicate** (`HasType Γ e τ`) and as a
  **function** (`typeOf : Ctx → Expr → Option Ty`), and how the two relate;
  rule induction; `cases` on derivations; `Decidable` instances.
- **Exercises:**
  - ★★ The checker is sound (`typeOf Γ e = some τ → HasType Γ e τ`) and
    complete (the converse).
  - ★ Types are unique.
  - ★★★ **Type soundness:** if `HasType Γ e τ` and `σ` is well-typed, then
    `eval e σ` is never `error typeError`, and when it returns a value, that
    value has type `τ`.
- **Reading:** _Concrete Semantics_ ch. 9; _Software Foundations_ (PLF),
  "Types".

### Unit 6: Statements and big-step semantics

- **Language:** Boa-Straight, which adds `skip`, `:=`, `;`, `if` and `assert`.
  There are no loops yet.
- **Topics:** `Outcome`; big-step semantics as an inductive relation; a total
  `exec` function, which is possible because nothing loops; induction on
  derivations; `generalizing`.
- **Exercises:**
  - ★★ The relation and the function agree.
  - ★★ The big-step relation is deterministic.
  - ★★★ Statement type soundness: well-typed statements never give
    `typeError`, and they keep the store well-typed.
- **Reading:** _Concrete Semantics_ §7.1–7.2; _Software Foundations_ (LF),
  "Imp" (`ceval`); _Hitchhiker's Guide to Logical Verification_, "Operational
  Semantics".

### Unit 7: Loops and non-termination

- **Language:** Boa-Loop, which adds `while`.
- **Topics:** why `def exec` no longer passes the termination checker; why
  `partial def` gives you nothing to prove things about; a fuel-based
  interpreter; big-step rules for `while`; the relationship between the two.
- **Exercises:**
  - ★ Fuel monotonicity: more fuel never changes a result that was already
    reached.
  - ★★ **Soundness:** `execFuel n s σ = some o → ⟨s, σ⟩ ⇓ o`.
  - ★★ **Adequacy:** `⟨s, σ⟩ ⇓ o → ∃ n, execFuel n s σ = some o`.
  - ★★ `while true {}` has no outcome.
  - ★★ Extend determinism and type soundness to loops.
- **Reading:** _Software Foundations_ (LF), "ImpCEvalFun"; _Concrete
  Semantics_ §7.2.

### Unit 8: Program equivalence and optimization

- **Topics:** behavioural equivalence `s₁ ≈ s₂`; proving it's an equivalence
  relation and a congruence (the `while` case needs induction on derivations);
  optimizations that respect errors.
- **Exercises:**
  - ★★ Loop unrolling:
    `while c s ≈ if c { s; while c s } else { skip }`.
  - ★★ `≈` is a congruence for `;`, `if` and `while`.
  - ★★★ A statement optimizer that folds constants in expressions, prunes
    `if true` and `if false`, and removes `while false`, with a proof that it
    preserves behaviour.
  - ★★★ (challenge) Dead-assignment elimination using liveness analysis. Note
    that `x := 1 / 0; x := 2` cannot drop the first assignment.
- **Reading:** _Software Foundations_ (PLF), "Equiv".

### Unit 9: Small-step semantics

- **Topics:** configurations; the step relation; reflexive–transitive closure,
  which we define ourselves; divergence as an infinite sequence of steps;
  progress and preservation.
- **Exercises:**
  - ★ The step relation is deterministic.
  - ★★ Big-step implies small-step: `⟨s, σ⟩ ⇓ o → ⟨s, σ⟩ →* final o`.
  - ★★★ Small-step implies big-step. The key lemma is "a step followed by a
    big-step run gives a big-step run".
  - ★★ `while true {}` diverges.
  - ★★ Type soundness as progress and preservation: a well-typed configuration
    is final, an error other than `typeError`, or can take a step.
- **Reading:** _Software Foundations_ (PLF), "Smallstep"; _Concrete
  Semantics_ §7.3.

### Unit 10: Compiling Boa to the BVM _(2 weeks)_

- **Language:** Boa-Loop, compiled to the full BVM (pc, jumps, store, errors).
- **Topics:** compiling booleans and short-circuiting using control flow;
  compiling `if`, `while` and `assert`; reasoning about code at an offset
  (`code = pre ++ c ++ post`); program-counter arithmetic, where `omega`
  helps a lot; forward simulation.
- **Exercises:**
  - ★★ Expression compilation is correct: running the compiled code pushes the
    encoded value, or reaches the matching error.
  - ★★★ **Compiler correctness (terminating runs):** if a well-typed program
    has `⟨s, σ⟩ ⇓ normal σ'`, then the compiled code runs from pc `0` to the
    end with an empty stack and the encoded `σ'`. If
    `⟨s, σ⟩ ⇓ error err`, the machine stops with `err`.
  - ★★★ (challenge) Preservation of divergence, so that a non-terminating
    program compiles to a non-terminating machine run.
- **Discussion:** why forward simulation plus a deterministic machine gives
  backward simulation, and how CompCert structures the same proof.
- **Reading:** _Concrete Semantics_ ch. 8; Leroy's lectures; Leroy, "Formal
  verification of a realistic compiler" (CACM 2009).

### Unit 11: Hoare logic

- **Language:** Boa, with the `invariant` annotation used for proofs.
- **Topics:** assertions as Lean predicates on stores (a shallow embedding);
  Hoare triples defined **semantically**, as partial correctness that includes
  "no runtime errors"; each Hoare rule proved as a theorem; loop invariants.
- **Exercises:**
  - ★★ Prove the rules: `skip`, assignment (using the Unit 3 substitution
    lemma, with the condition that `e` doesn't error), sequence, `if`, `while`,
    `assert` and consequence.
  - ★★ Verify: swapping two variables, `max`, the sum loop from LANGUAGE.md,
    and division by repeated subtraction.
  - ★★★ Verify GCD by repeated subtraction.
- **Reading:** _Software Foundations_ (PLF), "Hoare" and "Hoare2"; _Concrete
  Semantics_ ch. 12; _Hitchhiker's Guide_, "Hoare Logic".

### Unit 12: Verification-condition generation (a mini Dafny)

- **Language:** full Boa, including `requires`, `ensures` and programs.
- **Topics:** weakest preconditions; a VC generator that uses `invariant`
  annotations; translating Boa boolean expressions into Lean propositions;
  discharging the resulting VCs automatically with `simp`, `omega` and `grind`.
- **Exercises:**
  - ★★★ **VCGen soundness:** if the VCs are provable, the program is correct
    in the sense of LANGUAGE.md §6.
  - ★★ Verify every Unit 11 program again, now mostly automatically.
  - ★★★ (challenge) Total correctness with a `decreases` clause.
- **Reading:** _Software Foundations_ (PLF), "Hoare2" (decorated programs);
  _Concrete Semantics_ §12.2–12.4.

### Unit 13: Static analysis by abstract interpretation _(optional)_

- **Topics:** abstract domains (sign, then intervals); concretization; abstract
  evaluation; computing fixpoints for loops, including widening for intervals;
  soundness.
- **Exercises:**
  - ★★ Sign analysis, with a soundness proof.
  - ★★★ Interval analysis, with a proof that a program the analysis accepts as
    "safe" can never produce `divByZero`.
- **Reading:** _Concrete Semantics_ ch. 10 and 13.

### Unit 14: Front end and the end-to-end theorem

- **Topics:** embedding Boa syntax in Lean files with `declare_syntax_cat`
  and macros, so you can write `[boa| … ]`; a text parser written with Lean's
  parser combinators; a pretty printer; a command-line tool:
  `lake exe boa run|check|verify|compile file.boa`.
- **Exercises:**
  - ★★ Embedded syntax for the whole language.
  - ★★ A parser and printer with the round trip `parse (print p) = some p`,
    either proved or (as a fallback) property-tested with Plausible.
  - ★★★ **The end-to-end theorem:** if a program parses, type-checks and has
    valid VCs, then running its compiled BVM code from any valid starting state
    either diverges or halts in a state satisfying `ensures`.
- **Reading:** _Metaprogramming in Lean 4_, the chapters on syntax and macros.

---

## Final project (pick one)

1. **Python front end:** translate a subset of Python (ints, bools, `if`,
   `while` and assignment) into Boa, using CPython's `ast` module and JSON.
   Then do differential testing against CPython.
2. **Procedures:** add first-order recursive procedures with contracts,
   following the sketch in LANGUAGE.md §9. That means semantics, compilation
   with a call stack, and Hoare rules.
3. **Arrays:** add `int[]`, bounds checking, and verification of a sorting or
   searching algorithm.
4. **Divergence-preserving compiler:** finish the Unit 10 challenge using
   coinduction.
5. **Your choice**, with agreement.

---

## Reference texts

All of these are free online.

- Christiansen, _Functional Programming in Lean_: the Lean language.
- Avigad, de Moura, Kong, Ullrich, _Theorem Proving in Lean 4_: proofs and
  tactics.
- Baanen, Bentkamp, Blanchette, Hölzl, Limperg, _The Hitchhiker's Guide to
  Logical Verification_ (Lean 4 edition): semantics and Hoare logic in Lean.
- Nipkow, Klein, _Concrete Semantics_: the main text for the course's
  structure. It uses Isabelle, but the ideas carry over to Lean directly.
- Pierce et al., _Software Foundations_, Vol. 1–2: the same material in
  Coq/Rocq, with many exercises.
- Leroy, _Mechanized Semantics_ (Collège de France lectures): compilers and
  simulation proofs.
- _Metaprogramming in Lean 4_: syntax extensions (Unit 14).
- The _Lean Language Reference_: tactic documentation, including `grind`.
