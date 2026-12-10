# Design: the path to the finished tool

This is the plan for Units 5–14: the **core** definitions and theorems your
project will have at the end, which unit adds each one, and how they fit
together. Each unit's assignment follows it. It contains signatures and
statements only, no solutions.

In every assignment's required interface, each stub carries a `-- [core]` or
`-- [study]` comment.

The whole design has been checked in a prototype: every signature below
type-checks, the compiled code agrees with the interpreter, and the VCs of the
LANGUAGE.md §1 program (and of programs with procedure calls, including
recursive ones) are proved automatically by `simp` and `grind`. A full
reference solution builds against these interfaces. Its only `sorry` is the
Unit 10 divergence challenge.

## The finished tool

```
lake exe boa run      file.boa   # type-check, then interpret
lake exe boa check    file.boa   # type-check only
lake exe boa compile  file.boa   # type-check, optimize, print BVM code
lake exe boa verify   file.boa   # generate a Lean file stating `p.VCs`, prove it, check it with Lean
lake exe boa print    file.boa   # parse, then print the program back
```

`verify` can't run tactics itself, because an executable can't. It writes a
Lean file containing the parsed program and the theorem
`vcgen_sound p (by boa_vc)`, and runs Lean on that file. If Lean accepts the
file, the program is correct, and Lean's kernel has checked the proof.

The pipeline is: parse → type-check → (verify) → optimize → compile. The
end-to-end theorem covers all of it.

## Interfaces by unit

All in namespace `Boa`. **[study]** results are left out; see SYLLABUS.md.

### Unit 4 (done)

`Val`, `UnOp`, `BinOp`, `Expr`, `Error`, `Store`, `evalUnOp`, `evalBinOp`,
`eval`, `simplify`, `eval_simplify`.

### Unit 5: types

```lean
inductive Ty | int | bool
abbrev Ctx := Ident → Option Ty
def Val.ty : Val → Ty
def UnOp.ty : UnOp → Ty → Option Ty
def BinOp.ty : BinOp → Ty → Ty → Option Ty
inductive HasType (Γ : Ctx) : Expr → Ty → Prop
def typeOf (Γ : Ctx) : Expr → Option Ty
def StoreOk (Γ : Ctx) (σ : Store) : Prop := ∀ x τ, Γ x = some τ → (σ x).ty = τ

theorem typeOf_sound (Γ e τ) (h : typeOf Γ e = some τ) : HasType Γ e τ
theorem eval_typed (Γ σ e τ) (h : HasType Γ e τ) (hσ : StoreOk Γ σ) :
    eval σ e ≠ .error .typeError ∧ ∀ v, eval σ e = .ok v → v.ty = τ
theorem simplify_typed (Γ e τ) (h : HasType Γ e τ) : HasType Γ (simplify e) τ
```

`simplify_typed` keeps the optimizer type-preserving (`optimize_typed`).
Compiler correctness turned out not to need typing (see Unit 10), so it is
no longer on the end-to-end path.

### Units 6–7: statements

```lean
def update (σ : Store) (x : Ident) (v : Val) : Store
@[simp] theorem update_same … ; @[simp] theorem update_other …   -- ported from Unit 3

inductive Stmt
  | skip | assign (x : Ident) (e : Expr) | seq (s₁ s₂ : Stmt)
  | ite (c : Expr) (s₁ s₂ : Stmt) | assert (e : Expr)
  | while (c inv : Expr) (body : Stmt)              -- Unit 7
inductive Outcome | normal (σ : Store) | error (err : Error)

inductive BigStep : Stmt → Store → Outcome → Prop   -- LANGUAGE.md §6
def execFuel : Nat → Stmt → Store → Option Outcome  -- Unit 7; none = out of fuel
inductive StmtOk (Γ : Ctx) : Stmt → Prop
def checkStmt (Γ : Ctx) : Stmt → Bool

theorem execFuel_mono / execFuel_sound / execFuel_adequate
theorem checkStmt_sound (h : checkStmt Γ s = true) : StmtOk Γ s
theorem bigStep_typed (hs : StmtOk Γ s) (hσ : StoreOk Γ σ) (h : BigStep s σ o) :
    o ≠ .error .typeError ∧ ∀ σ', o = .normal σ' → StoreOk Γ σ'
```

Unit 6's total `exec : Stmt → Store → Outcome` is a stepping stone. It can't
handle `while`, so Unit 7 replaces it with `execFuel`, and its agreement
theorem is study.

### Unit 8: optimization

```lean
def Equiv (s₁ s₂ : Stmt) : Prop := ∀ σ o, BigStep s₁ σ o ↔ BigStep s₂ σ o
def optimize : Stmt → Stmt   -- simplify every expression; prune if/while on literals
theorem optimize_correct (s) : Equiv (optimize s) s
theorem optimize_typed (h : StmtOk Γ s) : StmtOk Γ (optimize s)
theorem optimize_noCalls (h : NoCalls s) : NoCalls (optimize s)   -- Unit 14
```

### Unit 9 (study) supplies one core piece

```lean
inductive Star (r : α → α → Prop) : α → α → Prop
```

### Unit 10: the BVM and the compiler

```lean
inductive Instr …                     -- LANGUAGE.md §7
structure MState where pc : Int; stack : List Int; store : Ident → Int
inductive StepResult | next (m : MState) | error (err : Error) | stuck
def exec1 (i : Instr) (m : MState) : StepResult         -- one instruction
def step (code : List Instr) (m : MState) : StepResult  -- exec1 at pc; stuck at pc = code.length
def MStep (code) (m m') : Prop := step code m = .next m'
inductive MResult | halted (m : MState) | error (err : Error) | stuck | outOfFuel
def runFuel (code : List Instr) : Nat → MState → MResult
def Val.enc : Val → Int ; def encStore (σ : Store) : Ident → Int
def compileExpr : Expr → List Instr
def compile : Stmt → List Instr
def CodeAt (code : List Instr) (pc : Int) (c : List Instr) : Prop   -- given, with its lemmas
def NoCalls : Stmt → Prop             -- Unit 13

theorem compile_normal (h : BigStep s σ (.normal σ')) :
    Star (MStep (compile s)) ⟨0, [], encStore σ⟩ ⟨(compile s).length, [], encStore σ'⟩
theorem compile_error (h : BigStep s σ (.error err)) (herr : err ≠ .typeError) :
    ∃ m, Star (MStep (compile s)) ⟨0, [], encStore σ⟩ m ∧ step (compile s) m = .error err
```

**No typing hypotheses.** Evaluation checks types dynamically, so a normal
run means every check passed, and the compiled code does the same work. The
only mismatch is a type error, which the machine doesn't detect, hence
`herr`. Unit 13 adds `P` first and `(hnc : NoCalls s)` after the run, and
`compile` maps a call to `[.fail]`.

### Unit 11: Hoare logic

```lean
abbrev Assn := Store → Prop
def holds   (σ : Store) (e : Expr) : Prop := eval σ e = .ok (.bool true)
def isFalse (σ : Store) (e : Expr) : Prop := eval σ e = .ok (.bool false)
def Hoare (pre : Assn) (s : Stmt) (post : Assn) : Prop :=
  ∀ σ o, pre σ → BigStep s σ o → ∃ σ', o = .normal σ' ∧ post σ'

theorem hoare_skip / hoare_seq / hoare_assert / hoare_consequence / …
theorem hoare_if (hc : ∀ σ, A σ → holds σ c ∨ isFalse σ c)
    (h₁ : Hoare (A ∧ holds c) s₁ Q) (h₂ : Hoare (A ∧ isFalse c) s₂ Q) : Hoare A (.ite c s₁ s₂) Q
theorem hoare_while (hc : ∀ σ, I σ → holds σ c ∨ isFalse σ c)
    (hs : Hoare (I ∧ holds c) s I) : Hoare I (.while c inv s) (I ∧ isFalse c)
theorem hoare_assign : Hoare (fun σ => ∃ v, eval σ e = .ok v ∧ Q (update σ x v)) (.assign x e) Q
```

Assertions are Lean predicates (a shallow embedding), so the assignment rule
is *semantic*: `Q (update σ x v)`. It doesn't use syntactic substitution, and
neither does anything else in the tool. Unit 3's substitution lemma is the
link between the two views, and that's study.

### Unit 12: VC generation

```lean
def Fits (ds : List (Ident × Ty)) (σ : Store) : Prop   -- declared: right type; others: int 0
def forallOfTy : Ty → (Val → Prop) → Prop               -- ∀ n : Int / ∀ b : Bool
def forallVals : List (Ident × Ty) → Store → (Store → Prop) → Prop
def fitsAll (ds) (F : Store → Prop) : Prop := forallVals ds (fun _ => .int 0) F
theorem fitsAll_iff (h : (ds.map Prod.fst).Nodup) : fitsAll ds F ↔ ∀ σ, Fits ds σ → F σ

def wp : Stmt → Assn → Assn
def vc (ds) : Stmt → Assn → Prop        -- one side condition per loop, over `fitsAll ds`

-- simp lemmas: holds/isFalse of and, or, not, binop, lit, var
@[simp] theorem holds_and : holds σ (.and a b) ↔ holds σ a ∧ holds σ b
…
```

Three decisions make the VCs provable automatically. The prototype showed
each one is necessary:

1. **VCs quantify with `fitsAll`, not `∀ σ`.** `simp` unfolds `fitsAll` into
   one `∀ n : Int` per declared variable, so store lookups become plain
   integer variables. Over an arbitrary `σ`, `σ "i"` is an unknown `Val`, and
   nothing can be proved about it.
2. **Conditions are stated with `holds`/`isFalse`, not `match eval σ c`.**
   Unfolding `eval` on `and`/`or` leaves `match`es on unknown booleans that
   neither `simp` nor `grind` gets through. The `holds_and`-style lemmas turn
   them into `∧`/`∨` without opening `eval`'s `and`/`or` cases. They hold
   however `eval` is written.
3. **`wp` of a loop is just its invariant.** Loops are checked in `vc`,
   quantified over all stores that fit. Type soundness guarantees that the
   stores reached at run time do fit. That's why `vcgen_sound` assumes the
   program type-checks.

What's left after `simp` is a formula over `Int`s. `grind` proves the
LANGUAGE.md §1 VCs, including the nonlinear step. The `boa_vc` tactic is
`simp [the definitions] ; grind`.

### Unit 13: procedures

Procedures add one constructor, one structure, and a **procedure environment
argument `P : PEnv`** to `BigStep`, `execFuel`, `StmtOk`, `checkStmt`,
`Equiv`, `Hoare`, `wp` and `vc`. That's a mechanical migration: add `P`
everywhere and handle the new constructor.

```lean
  | call (x f : Ident) (args : List Expr)        -- new Stmt constructor
structure Proc where
  params : List (Ident × Ty)
  locals : List (Ident × Ty)
  result : Ident × Ty
  requires : Expr
  ensures : Expr
  body : Stmt
abbrev PEnv := Ident → Option Proc
def evalArgs (σ : Store) (args : List Expr) : Except Error (List Val)
def callStore (p : Proc) (vs : List Val) : Store
def fv : Expr → List Ident                -- ported from Unit 3
theorem eval_agree (h : ∀ x ∈ fv e, σ₁ x = σ₂ x) : eval σ₁ e = eval σ₂ e  -- ported from Unit 3

inductive ArgsOk (Γ : Ctx) : List Expr → List (Ident × Ty) → Prop  -- arguments typed
inductive ValsOk : List Val → List (Ident × Ty) → Prop              -- values typed
structure ProcOk (P : PEnv) (p : Proc) : Prop   -- distinct names, body typed, params read-only,
                                                -- contract typed, `ensures` reads only params and result
def PEnvOk (P : PEnv) : Prop := ∀ f p, P f = some p → ProcOk P p
theorem bigStep_typed (hP : PEnvOk P) (hs : StmtOk P Γ s) (hσ : StoreOk Γ σ) (h : BigStep P s σ o) : …
theorem bigStep_unchanged (h : BigStep P s σ (.normal σ')) (hx : x ∉ assigns s) : σ' x = σ x

def ProcCorrect (P : PEnv) (p : Proc) : Prop   -- every run from a `requires` store ends in `ensures`
theorem ensures_transfer (hok : ProcOk P p) (hb : BigStep P p.body (callStore p vs) (.normal σf)) :
    holds σf p.ensures ↔ holds (update (callStore p vs) p.result.1 (σf p.result.1)) p.ensures
theorem hoare_call (hP : PEnvOk P) (hp : P f = some p) (hc : ProcCorrect P p) : Hoare P (…) (.call x f args) Q

def ProcVerified (P : PEnv) (p : Proc) : Prop :=
  vc P p.vars p.body (holds · p.ensures) ∧
  forallVals p.params (initStore p.vars) (fun σ => holds σ p.requires → wp P p.body (holds · p.ensures) σ)
theorem procs_correct (hwf : p.check = true) (h : p.VCs) : ∀ f q, p.penv f = some q → ProcCorrect p.penv q
```

`wp` of a call uses only the callee's contract, never its body: modular
verification. `eval_agree` is why that's sound. `ensures` is evaluated on the
callee's starting store with the result filled in, and it only reads params,
which the body can't change, and the result. Soundness is a rule induction on
the run: the callee's body run is a sub-derivation of the call, so the
induction hypothesis covers recursive calls with no extra measure.

`ProcVerified` quantifies over the arguments only (`forallVals` over the
parameters, starting from `initStore`), so `simp` unfolds a procedure's VCs
into one integer per parameter, like `fitsAll` for a program.

The small-step semantics gets no call rule: `bigStep_star` and `progress`
take `(hnc : NoCalls s)`.

### Programs and the end-to-end theorem (Units 12–14)

```lean
structure Program where
  name : Ident
  procs : List (Ident × Proc)      -- added in Unit 13
  decls : List (Ident × Ty)
  requires ensures : Expr
  body : Stmt
def Program.penv (p : Program) : PEnv
def Program.check (p : Program) : Bool            -- LANGUAGE.md §5 well-formedness
def Program.Correct (p : Program) : Prop          -- LANGUAGE.md §6
theorem vcgen_sound (hwf : p.check = true) (h : p.VCs) : p.Correct

def Program.VCs (p : Program) : Prop :=
  (∀ q ∈ p.procs, ProcVerified p.penv q.2) ∧ vc … p.body … ∧ fitsAll p.decls (…)

def parse (src : String) : Except String Program
def Program.print (p : Program) : String
def cli (args : List String) : IO UInt32       -- `Main.lean` only calls this

theorem end_to_end (hp : parse src = .ok p) (hwf : p.check = true) (hvc : p.VCs)
    (hnc : NoCalls p.body) (hσ : Fits p.decls σ) (hpre : holds σ p.requires) :
    (∃ σ', BigStep p.penv p.body σ (.normal σ') ∧ holds σ' p.ensures ∧
      Star (MStep (compile (optimize p.body)))
        ⟨0, [], encStore σ⟩ ⟨(compile (optimize p.body)).length, [], encStore σ'⟩) ∨
    (∀ o, ¬ BigStep p.penv p.body σ o)
```

In words: a verified program either runs forever, or ends normally in a state
satisfying `ensures`, and then the compiled, optimized code reaches that
same state on the BVM. It never ends in an error. The theorem does **not**
say the machine runs forever when the source does. That needs the Unit 10
divergence challenge. It covers compiled code only for programs without
calls, unless you do the Unit 13 compilation challenge.

## Decisions the prototype changed

- **Substitution isn't on the critical path.** Assignment is semantic, so
  `subst` and the substitution lemma stay study. Only `update` (Unit 6) and
  `fv`/`eval_agree` (Unit 13) are ported from Unit 3.
- **Program correctness quantifies over stores that fit the declarations**,
  meaning undeclared names hold `int 0`, not over every well-typed store.
  That's what lets `fitsAll` turn VCs into integer formulas.
- **Unit 6's `exec` and its agreement theorem are study.** Unit 7 replaces
  them.
- **New core results:** `simplify_typed` (Unit 5), `optimize_typed`
  (Unit 8), and the `holds`/`isFalse` simp lemmas (Unit 12).
- **Compiler correctness has no typing hypotheses** (Unit 10). The error
  theorem assumes `err ≠ .typeError` instead. The machine's `step` is defined
  through `exec1`, and `CodeAt` (code at an offset) is given with its lemmas.
- **`hoare_if` and `hoare_while` state their side conditions with
  `holds`/`isFalse`**, the same vocabulary the VCs use.
- **`ctxOf` moves to the statement module** in Unit 13, because `ProcOk`
  needs it.
- **Embedded syntax:** `and` and `or` are reserved words in files that import
  the syntax module (a non-reserved keyword can't follow an operand). The
  other keywords are non-reserved.
- **`verify` prints the program with `repr`**, which Lean parses back, rather
  than through the embedded syntax.
- **The end-to-end theorem says "terminates correctly or diverges"** about
  the source, with machine behaviour for terminating runs.
