# Verified Language Implementation in Lean 4

_A one-semester course in mechanized semantics and software verification._

## Course description

We build one small programming language, **Boa** (specified in
[LANGUAGE.md](LANGUAGE.md)), one feature at a time. For each feature we write an
interpreter or compiler in Lean and prove things about it. By the end of the
course your project is a working tool,
`lake exe boa run|check|verify|compile file.boa`, built from:

- a type checker that provably rules out type errors,
- an interpreter and equivalent formal semantics,
- a compiler to a stack machine with a correctness proof,
- an optimizer that provably preserves program behaviour,
- a Hoare logic and a verification-condition generator: a tiny Dafny that
  proves programs, including ones with procedures, free of runtime errors and
  correct with respect to their specifications.

Boa stays small (unbounded integers, booleans, `while`, procedures; no arrays
or heap), but within that, a program that `boa verify` accepts really is
correct, and the theorems say so.

### How the course is organized

Each unit makes one guarantee stronger:

> Units 1–4 say what programs **mean**. Unit 5 rules out **type errors**.
> Units 6–9 pin down **execution**, including loops that never end. Unit 10
> proves the **compiler** preserves meaning. Units 11–12 rule out the remaining
> runtime errors (`divByZero`, `assertFail`) and prove **functional
> correctness**. Unit 13 makes verification **modular** with procedures and
> contracts. Unit 14 turns it all into a command-line tool.

### Core and study

Every exercise is tagged:

- **[core]**: part of the final tool, or a theorem that its main guarantees
  (type soundness, compiler correctness, VC-generator soundness, the
  end-to-end theorem) depend on. Later units build on it.
- **[study]**: there to teach an idea or technique. It stays in your project,
  but nothing later depends on it.

Units 1–3 are all study: they teach the techniques on a smaller language, and
their code lives in `Boa.Arith`. The parts that the tool needs are ported to
the full language when they're needed: store update in Unit 6, and free
variables with `eval_agree` in Unit 13.

[DESIGN.md](DESIGN.md) lists every core definition and theorem, with its
exact statement, and shows how they fit together into the tool and the
end-to-end theorem.

Each unit from Unit 4 on ends with a **milestone**: what the project can do
once the unit is done.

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

All exercises: **[study]**.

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

All exercises: **[study]**.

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

All exercises: **[study]**.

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

All exercises: **[study]**. Unit 6 ports `update` and its two lemmas to the
full language, and Unit 13 ports `fv` and `eval_agree`. Substitution stays
study: the tool's Hoare logic is semantic (see Unit 11).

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
    `eval env (subst x e' e) = eval (update env x (eval env e')) e`. It's
    why the textbook assignment rule of Hoare logic, `{Q[x := e]} x := e {Q}`,
    is correct.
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
  - ★ **[core]** Operators and `eval`, with floor-division test cases that
    match Python (`-7 / 2 = -4`, `7 % -2 = -1`, and so on).
  - ★ **[study]** Short-circuiting: `eval σ (and (lit false) e) = ok (bool
    false)` for _every_ `e`, including ones that would raise an error.
  - ★★ **[study]** Find counterexamples to `not (not e) = e` and `e * 0 = 0`,
    then prove versions with a hypothesis that makes them true.
  - ★★★ **[core]** `simplify`, the expression optimizer the tool uses: fold
    operations that succeed (folding `1 / 0` to anything is a bug) and
    short-circuit `and`/`or` on literals, with a proof that it preserves
    `eval`, errors included. **[study]** part: decide which of Unit 1's
    algebraic rules are still correct, and drop or restrict the rest.
- **Milestone:** evaluate and optimize any Boa expression.
- **Reading:** _Functional Programming in Lean_, "Monads"; _Concrete
  Semantics_ §3.2.

### Unit 5: Static types

- **Language:** Boa-Expr with a type checker.
- **Topics:** typing as an **inductive predicate** (`HasType Γ e τ`) and as a
  **function** (`typeOf : Ctx → Expr → Option Ty`), and how the two relate;
  rule induction; `cases` on derivations; `Decidable` instances.
- **Exercises:**
  - ★★ **[core]** The checker is sound:
    `typeOf Γ e = some τ → HasType Γ e τ`.
  - ★★ **[study]** The checker is complete (the converse), types are
    unique, and a `Decidable` instance lets `decide` check typing.
  - ★★ **[core]** `simplify` preserves types. The tool type-checks the source
    but compiles the optimized code, and compiler correctness needs it typed.
  - ★★★ **[core]** **Type soundness:** if `HasType Γ e τ` and `σ` is
    well-typed, then `eval σ e` is never `error typeError`, and when it
    returns a value, that value has type `τ`.
- **Milestone:** reject ill-typed expressions before running them.
- **Reading:** _Concrete Semantics_ ch. 9; _Software Foundations_ (PLF),
  "Types".

### Unit 6: Statements and big-step semantics

- **Language:** Boa-Straight, which adds `skip`, `:=`, `;`, `if` and `assert`.
  There are no loops yet.
- **Topics:** `Outcome`; big-step semantics as an inductive relation; a total
  `exec` function, which is possible because nothing loops; induction on
  derivations; `generalizing`.
- **Exercises:**
  - ★ **[core]** Port `update`, `update_same` and `update_other` from Unit 3.
  - ★★ **[study]** The relation and the function agree. (Unit 7 replaces
    `exec` with a fuel-based interpreter and proves this again.)
  - ★★ **[study]** The big-step relation is deterministic.
  - ★ **[core]** A statement checker, `checkStmt`, and its soundness.
  - ★★★ **[core]** Statement type soundness: well-typed statements never give
    `typeError`, and they keep the store well-typed.
- **Milestone:** type-check and run straight-line programs.
- **Reading:** _Concrete Semantics_ §7.1–7.2; _Software Foundations_ (LF),
  "Imp" (`ceval`); _Hitchhiker's Guide to Logical Verification_, "Operational
  Semantics".

### Unit 7: Loops and non-termination

- **Language:** Boa-Loop, which adds `while`.
- **Topics:** why `def exec` no longer passes the termination checker; why
  `partial def` gives you nothing to prove things about; a fuel-based
  interpreter; big-step rules for `while`; the relationship between the two.
- **Exercises:**
  - ★ **[core]** The fuel interpreter `execFuel`, and fuel monotonicity:
    more fuel never changes a result that was already reached.
  - ★★ **[core]** **Soundness:** `execFuel n s σ = some o → ⟨s, σ⟩ ⇓ o`.
  - ★★ **[core]** **Adequacy:** `⟨s, σ⟩ ⇓ o → ∃ n, execFuel n s σ = some o`.
  - ★★ **[study]** `while true {}` has no outcome, and determinism again,
    without `exec`.
  - ★★ **[core]** Extend the checker and type soundness to loops.
- **Milestone:** run any Boa statement, with a fuel limit.
- **Reading:** _Software Foundations_ (LF), "ImpCEvalFun"; _Concrete
  Semantics_ §7.2.

### Unit 8: Program equivalence and optimization

- **Topics:** behavioural equivalence `s₁ ≈ s₂`; proving it's an equivalence
  relation and a congruence (the `while` case needs induction on derivations);
  optimizations that respect errors.
- **Exercises:**
  - ★ **[core]** `≈` is an equivalence relation.
  - ★★ **[study]** Loop unrolling:
    `while c s ≈ if c { s; while c s } else { skip }`.
  - ★★ **[core]** `≈` is a congruence for `;`, `if` and `while`.
  - ★★★ **[core]** A statement optimizer that runs `simplify` on every
    expression, prunes `if true` and `if false`, and removes `while false`,
    with a proof that it preserves behaviour and types.
  - ★★★ **[study]** (challenge) Dead-assignment elimination using liveness
    analysis. Note that `x := 1 / 0; x := 2` cannot drop the first
    assignment.
- **Milestone:** optimize statements before running them.
- **Reading:** _Software Foundations_ (PLF), "Equiv".

### Unit 9: Small-step semantics

All exercises: **[study]**, except the definition of `Star` (the
reflexive–transitive closure) and two lemmas about it, which Unit 10 uses. The
tool runs programs with the Unit 7 interpreter; this unit shows a third
semantics and the progress-and-preservation style of type soundness.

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
  - ★ **[core]** The compiler, including short-circuiting `and`/`or`.
  - ★★ **[core]** Expression compilation is correct: running the compiled
    code pushes the encoded value, or reaches the matching error.
  - ★★★ **[core]** **Compiler correctness (terminating runs):** if
    `⟨s, σ⟩ ⇓ normal σ'`, then the compiled code runs from pc `0` to the end
    with an empty stack and the encoded `σ'`. No typing assumption is needed:
    a run that ends normally passed every run-time check.
  - ★★ **[core]** If `⟨s, σ⟩ ⇓ error err` and `err` isn't `typeError`, the
    machine stops with `err`.
  - ★★★ **[study]** (challenge) Preservation of divergence, so that a
    non-terminating program compiles to a non-terminating machine run.
- **Milestone:** compile programs and run them on the BVM.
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
  - ★★ **[core]** Prove the rules: `skip`, assignment, sequence, `if`,
    `while`, `assert` and consequence. Assertions are Lean predicates, so the
    assignment rule is semantic: `{fun σ => Q (σ[x ↦ ⟦e⟧σ])} x := e {Q}`, with
    the condition that `e` doesn't error. The lecture relates it to the
    textbook rule `{Q[x := e]}`, which is Unit 3's substitution lemma.
  - ★★ **[study]** Verify: swapping two variables, `max`, the sum loop from
    LANGUAGE.md, and division by repeated subtraction.
  - ★★★ **[study]** Verify GCD by repeated subtraction.
- **Milestone:** prove Boa programs correct by hand, in Lean.
- **Reading:** _Software Foundations_ (PLF), "Hoare" and "Hoare2"; _Concrete
  Semantics_ ch. 12; _Hitchhiker's Guide_, "Hoare Logic".

### Unit 12: Verification-condition generation (a mini Dafny)

- **Language:** full Boa, including `requires`, `ensures` and programs.
- **Topics:** weakest preconditions; a VC generator that uses `invariant`
  annotations; translating Boa boolean expressions into Lean propositions;
  stating VCs so that `simp` turns them into plain integer formulas;
  discharging those automatically with `grind`; a `boa_vc` tactic.
- **Exercises:**
  - ★★ **[core]** The `holds`/`isFalse` lemmas for `and`, `or` and `not`, and
    `fitsAll`, which turns "every store that fits the declarations" into one
    Lean variable per declared Boa variable.
  - ★ **[core]** The well-formedness checker for programs.
  - ★★★ **[core]** **VCGen soundness:** if the VCs are provable, the program
    is correct in the sense of LANGUAGE.md §6.
  - ★★ **[core]** The `boa_vc` tactic: `simp` with the right definitions and
    lemmas, then `grind`.
  - ★★ **[study]** Verify the Unit 11 programs again (all but GCD, whose
    specification Boa can't express), each in one line.
  - ★★★ **[study]** (challenge, ungraded) Total correctness with a
    `decreases` clause.
- **Milestone:** verify annotated programs automatically.
- **Reading:** _Software Foundations_ (PLF), "Hoare2" (decorated programs);
  _Concrete Semantics_ §12.2–12.4.

### Unit 13: Procedures and contracts _(2 weeks)_

- **Language:** Boa-Proc, which adds first-order, possibly recursive
  procedures with `requires`/`ensures` contracts and `x := call f(a, b)`
  (LANGUAGE.md §9).
- **Topics:** procedure environments, added as an argument to the semantics,
  the type checker and the verifier (a mechanical migration); call-by-value
  and local scope; fuel for recursion; **modular verification**: a call is
  checked against the callee's contract, never its body; why that's sound for
  recursive procedures (partial correctness).
- **Exercises:**
  - ★ **[core]** Port `fv` and `eval_agree` from Unit 3. They're why the
    callee's `ensures` can be checked without its final store.
  - ★★ **[core]** Extend the interpreter, the big-step semantics and typing
    to calls, and keep the Unit 5–7 theorems. The small-step semantics and
    the compiler stay call-free (`NoCalls`).
  - ★★ **[core]** The Hoare rule for calls.
  - ★★★ **[core]** **Modular soundness:** if every procedure's body meets its
    contract, judging calls by their contracts, every procedure and the
    program are correct.
  - ★★ **[study]** Verify a recursive procedure (multiplication by repeated
    addition) in one line.
  - ★★★ **[study]** (challenge, ungraded) Compile calls to the BVM with a
    call stack, and extend compiler correctness.
- **Milestone:** verify programs made of procedures, one procedure at a time.
- **Reading:** Leino, "Dafny: An Automatic Program Verifier for Functional
  Correctness" (LPAR 2010), for how a real tool does it.

### Unit 14: Front end and the end-to-end theorem

- **Topics:** embedding Boa syntax in Lean files with `declare_syntax_cat`
  and macros, so you can write `[boa| … ]`; a parser over tokens in
  `StateT … (Except String)`; a printer; a command-line tool:
  `lake exe boa run|check|compile|verify|print file.boa`, where `verify`
  writes a Lean file and runs Lean on it; what the end-to-end theorem does and
  doesn't promise.
- **Exercises:**
  - ★★ **[core]** Embedded syntax for the whole language, which `boa_vc`
    sees through.
  - ★★ **[core]** A parser that agrees with the embedded syntax.
  - ★★ **[core]** A printer, checked by the round trip `parse (print p) = p`
    on programs the parser produces.
  - ★★ **[core]** The CLI.
  - ★★★ **[core]** **The end-to-end theorem:** if a program parses,
    type-checks and has valid VCs, then from every valid starting state it
    either diverges, or ends normally in a state satisfying `ensures`, and
    then its optimized, compiled BVM code reaches that same state. (Compiled
    code is covered for programs without calls, unless you did the Unit 13
    challenge. "The machine diverges too" needs the Unit 10 challenge.)
- **Milestone:** the finished tool.
- **Reading:** _Metaprogramming in Lean 4_, the chapters on syntax and macros.

---

## Final project (pick one)

1. **Python front end:** translate a subset of Python (ints, bools, `if`,
   `while` and assignment) into Boa, using CPython's `ast` module and JSON.
   Then do differential testing against CPython.
2. **Arrays:** add `int[]`, bounds checking, and verification of a sorting or
   searching algorithm.
3. **Static analysis by abstract interpretation:** sign analysis, then
   intervals with widening, with a proof that a program the interval analysis
   accepts can never produce `divByZero`. (_Concrete Semantics_ ch. 10 and 13.)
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
