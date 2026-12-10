# Assignment 13: Procedures and contracts

You'll add procedures to Boa (LANGUAGE.md §9): run them, type-check them,
and verify them modularly, one procedure at a time. Most of the work is a
migration. Every relation and function that runs statements gets a
procedure environment `P`, and every proof by cases or induction on
statements gets a `call` case. The new ideas are in P3 and P4.

## Setting up

This unit changes earlier modules rather than adding a new one. Before you
start, commit, so that you can see the whole migration as one diff.

1. Add the `call` constructor at the end of `Stmt`, and add `P : PEnv` as the
   first argument of `BigStep`, `execFuel`, `StmtOk`, `checkStmt`, `Equiv`,
   `Hoare`, `wp` and `vc`.
2. Fix each module in import order until everything builds. Most fixes are
   "pass `P` along". A `variable {P : PEnv}` at the top of a module saves
   writing it in every statement.
3. The **small-step semantics and the compiler don't handle calls**:
   - `SmallStep` gets no call rule. `bigStep_star` and `progress` take an
     extra hypothesis `(hnc : NoCalls s)`. `Finishes`, `step_finishes`,
     `star_bigStep` and `CfgOk` take `P`.
   - `compile` maps a call to `[.fail]`. `compile_normal`, `compile_error`
     and `compile_diverges` take `P` first and `(hnc : NoCalls s)` after
     the run.
   - In an induction on a run, a hypothesis like `hnc` that mentions the
     statement is carried along, so each induction hypothesis takes a
     `NoCalls` argument for the smaller statement (`hnc.1`, `hnc.2` or `hnc`).
4. The Unit 12 programs get `procs := []`, and `boa_vc` has to unfold the
   new definitions too: `Program.penv`, `ProcVerified`, `callStore`,
   `bindParams`, `initStore`, `Proc.vars`, `Ty.default` and `evalArgs`.

Earlier graders check the earlier interface, so they won't pass after the
migration. That's expected, since each unit is graded at its own submission.

## Required interface

The new and changed items are below. Everything else keeps its Unit 12
signature, apart from the `P` and `NoCalls` arguments described above.

```lean
namespace Boa

/-! ### Free variables (ported from Unit 3) -/

-- [core]
def fv : Expr → List Ident := sorry

-- [core]
theorem eval_agree (σ₁ σ₂ : Store) (e : Expr) (h : ∀ x ∈ fv e, σ₁ x = σ₂ x) :
    eval σ₁ e = eval σ₂ e := sorry

/-! ### Procedures -/

-- [core] A new last constructor of `Stmt`:
--   | call (x f : Ident) (args : List Expr)    -- x := call f(args)

-- [core]
def Ty.default : Ty → Val
  | .int => .int 0
  | .bool => .bool false

-- [core]
structure Proc where
  params : List (Ident × Ty)
  locals : List (Ident × Ty)
  result : Ident × Ty
  requires : Expr
  ensures : Expr
  body : Stmt
  deriving Repr

-- [core]
abbrev PEnv := Ident → Option Proc

-- [core]
def Proc.vars (p : Proc) : List (Ident × Ty) := p.params ++ p.locals ++ [p.result]

-- [core]
/-- Every listed name holds its type's default; every other name holds `int 0`. -/
def initStore : List (Ident × Ty) → Store
  | [] => fun _ => .int 0
  | (x, τ) :: ds => update (initStore ds) x τ.default

-- [core]
def bindParams : List (Ident × Ty) → List Val → Store → Store
  | (x, _) :: ps, v :: vs, σ => bindParams ps vs (update σ x v)
  | _, _, σ => σ

-- [core]
/-- The callee's starting store: defaults, then the arguments bound to the parameters. -/
def callStore (p : Proc) (vs : List Val) : Store := bindParams p.params vs (initStore p.vars)

-- [core] left to right; the first error wins
def evalArgs (σ : Store) : List Expr → Except Error (List Val) := sorry

/-! ### Semantics: every relation and function that runs statements takes `P` -/

-- [core] The Unit 7 rules, with `P` passed along, and four new ones.
inductive BigStep (P : PEnv) : Stmt → Store → Outcome → Prop where
  | skip (σ : Store) : BigStep P .skip σ (.normal σ)
  | assign_ok (x : Ident) (e : Expr) (σ : Store) (v : Val) :
      eval σ e = .ok v → BigStep P (.assign x e) σ (.normal (update σ x v))
  | assign_err (x : Ident) (e : Expr) (σ : Store) (err : Error) :
      eval σ e = .error err → BigStep P (.assign x e) σ (.error err)
  | seq_normal (s₁ s₂ : Stmt) (σ σ' : Store) (o : Outcome) :
      BigStep P s₁ σ (.normal σ') → BigStep P s₂ σ' o → BigStep P (.seq s₁ s₂) σ o
  | seq_err (s₁ s₂ : Stmt) (σ : Store) (err : Error) :
      BigStep P s₁ σ (.error err) → BigStep P (.seq s₁ s₂) σ (.error err)
  | ite_true (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (o : Outcome) :
      eval σ c = .ok (.bool true) → BigStep P s₁ σ o → BigStep P (.ite c s₁ s₂) σ o
  | ite_false (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (o : Outcome) :
      eval σ c = .ok (.bool false) → BigStep P s₂ σ o → BigStep P (.ite c s₁ s₂) σ o
  | ite_err (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (err : Error) :
      eval σ c = .error err → BigStep P (.ite c s₁ s₂) σ (.error err)
  | ite_int (c : Expr) (s₁ s₂ : Stmt) (σ : Store) (n : Int) :
      eval σ c = .ok (.int n) → BigStep P (.ite c s₁ s₂) σ (.error .typeError)
  | assert_true (e : Expr) (σ : Store) :
      eval σ e = .ok (.bool true) → BigStep P (.assert e) σ (.normal σ)
  | assert_false (e : Expr) (σ : Store) :
      eval σ e = .ok (.bool false) → BigStep P (.assert e) σ (.error .assertFail)
  | assert_err (e : Expr) (σ : Store) (err : Error) :
      eval σ e = .error err → BigStep P (.assert e) σ (.error err)
  | assert_int (e : Expr) (σ : Store) (n : Int) :
      eval σ e = .ok (.int n) → BigStep P (.assert e) σ (.error .typeError)
  | while_false (c inv : Expr) (s : Stmt) (σ : Store) :
      eval σ c = .ok (.bool false) → BigStep P (.while c inv s) σ (.normal σ)
  | while_true (c inv : Expr) (s : Stmt) (σ σ' : Store) (o : Outcome) :
      eval σ c = .ok (.bool true) → BigStep P s σ (.normal σ') →
      BigStep P (.while c inv s) σ' o → BigStep P (.while c inv s) σ o
  | while_body_err (c inv : Expr) (s : Stmt) (σ : Store) (err : Error) :
      eval σ c = .ok (.bool true) → BigStep P s σ (.error err) →
      BigStep P (.while c inv s) σ (.error err)
  | while_err (c inv : Expr) (s : Stmt) (σ : Store) (err : Error) :
      eval σ c = .error err → BigStep P (.while c inv s) σ (.error err)
  | while_int (c inv : Expr) (s : Stmt) (σ : Store) (n : Int) :
      eval σ c = .ok (.int n) → BigStep P (.while c inv s) σ (.error .typeError)
  | call_ok (x f : Ident) (args : List Expr) (σ : Store) (p : Proc) (vs : List Val) (σf : Store) :
      P f = some p → evalArgs σ args = .ok vs → vs.length = p.params.length →
      BigStep P p.body (callStore p vs) (.normal σf) →
      BigStep P (.call x f args) σ (.normal (update σ x (σf p.result.1)))
  | call_body_err (x f : Ident) (args : List Expr) (σ : Store) (p : Proc) (vs : List Val)
      (err : Error) :
      P f = some p → evalArgs σ args = .ok vs → vs.length = p.params.length →
      BigStep P p.body (callStore p vs) (.error err) → BigStep P (.call x f args) σ (.error err)
  | call_args_err (x f : Ident) (args : List Expr) (σ : Store) (err : Error) :
      evalArgs σ args = .error err → BigStep P (.call x f args) σ (.error err)
  | call_bad (x f : Ident) (args : List Expr) (σ : Store) (vs : List Val) :
      evalArgs σ args = .ok vs → (∀ p, P f = some p → vs.length ≠ p.params.length) →
      BigStep P (.call x f args) σ (.error .typeError)

-- [core]
def execFuel (P : PEnv) : Nat → Stmt → Store → Option Outcome := sorry

-- [core]
theorem execFuel_mono (P : PEnv) (n m : Nat) (s : Stmt) (σ : Store) (o : Outcome)
    (h : execFuel P n s σ = some o) (hnm : n ≤ m) : execFuel P m s σ = some o := sorry

-- [core]
theorem execFuel_sound (P : PEnv) (n : Nat) (s : Stmt) (σ : Store) (o : Outcome)
    (h : execFuel P n s σ = some o) : BigStep P s σ o := sorry

-- [core]
theorem execFuel_adequate (P : PEnv) (s : Stmt) (σ : Store) (o : Outcome)
    (h : BigStep P s σ o) : ∃ n, execFuel P n s σ = some o := sorry

-- [core]
theorem bigStep_det {P : PEnv} {s : Stmt} {σ : Store} {o₁ o₂ : Outcome}
    (h₁ : BigStep P s σ o₁) (h₂ : BigStep P s σ o₂) : o₁ = o₂ := sorry

/-! ### Typing -/

-- [core] moved here from Unit 12
def ctxOf (ds : List (Ident × Ty)) : Ctx := fun x => ds.lookup x

-- [core]
/-- Each argument has its parameter's type (and there are as many as parameters). -/
inductive ArgsOk (Γ : Ctx) : List Expr → List (Ident × Ty) → Prop where
  | nil : ArgsOk Γ [] []
  | cons {a : Expr} {as : List Expr} {x : Ident} {τ : Ty} {ps : List (Ident × Ty)} :
      HasType Γ a τ → ArgsOk Γ as ps → ArgsOk Γ (a :: as) ((x, τ) :: ps)

-- [core] The Unit 7 rules, with `P`, and one new one.
inductive StmtOk (P : PEnv) (Γ : Ctx) : Stmt → Prop where
  | skip : StmtOk P Γ .skip
  | assign (x : Ident) (e : Expr) (τ : Ty) :
      Γ x = some τ → HasType Γ e τ → StmtOk P Γ (.assign x e)
  | seq (s₁ s₂ : Stmt) : StmtOk P Γ s₁ → StmtOk P Γ s₂ → StmtOk P Γ (.seq s₁ s₂)
  | ite (c : Expr) (s₁ s₂ : Stmt) :
      HasType Γ c .bool → StmtOk P Γ s₁ → StmtOk P Γ s₂ → StmtOk P Γ (.ite c s₁ s₂)
  | assert (e : Expr) : HasType Γ e .bool → StmtOk P Γ (.assert e)
  | while (c inv : Expr) (s : Stmt) :
      HasType Γ c .bool → HasType Γ inv .bool → StmtOk P Γ s → StmtOk P Γ (.while c inv s)
  | call (x f : Ident) (args : List Expr) (p : Proc) :
      P f = some p → Γ x = some p.result.2 → ArgsOk Γ args p.params →
      StmtOk P Γ (.call x f args)

-- [core]
def checkStmt (P : PEnv) (Γ : Ctx) : Stmt → Bool := sorry

-- [core]
theorem checkStmt_sound (P : PEnv) (Γ : Ctx) (s : Stmt) (h : checkStmt P Γ s = true) :
    StmtOk P Γ s := sorry

-- [core]
/-- The variables a statement may assign (in its own store). -/
def assigns : Stmt → List Ident
  | .assign x _ | .call x _ _ => [x]
  | .seq s₁ s₂ | .ite _ s₁ s₂ => assigns s₁ ++ assigns s₂
  | .while _ _ s => assigns s
  | .skip | .assert _ => []

-- [core] LANGUAGE.md §9
structure ProcOk (P : PEnv) (p : Proc) : Prop where
  nodup : (p.vars.map Prod.fst).Nodup
  body : StmtOk P (ctxOf p.vars) p.body
  params_ro : ∀ x ∈ p.params.map Prod.fst, x ∉ assigns p.body
  requires : HasType (ctxOf p.vars) p.requires .bool
  ensures : HasType (ctxOf p.vars) p.ensures .bool
  ensures_fv : ∀ x ∈ fv p.ensures, x ∈ p.params.map Prod.fst ∨ x = p.result.1

-- [core]
def PEnvOk (P : PEnv) : Prop := ∀ f p, P f = some p → ProcOk P p

-- [core]
/-- Values with the parameters' types, one per parameter. -/
inductive ValsOk : List Val → List (Ident × Ty) → Prop where
  | nil : ValsOk [] []
  | cons {v : Val} {vs : List Val} {x : Ident} {τ : Ty} {ps : List (Ident × Ty)} :
      v.ty = τ → ValsOk vs ps → ValsOk (v :: vs) ((x, τ) :: ps)

-- [core]
theorem evalArgs_typed {Γ : Ctx} {σ : Store} {args : List Expr} {ps : List (Ident × Ty)}
    (ha : ArgsOk Γ args ps) (hσ : StoreOk Γ σ) :
    evalArgs σ args ≠ .error .typeError ∧ ∀ vs, evalArgs σ args = .ok vs → ValsOk vs ps := sorry

-- [core]
theorem bigStep_typed (P : PEnv) (Γ : Ctx) (s : Stmt) (σ : Store) (o : Outcome)
    (hP : PEnvOk P) (hs : StmtOk P Γ s) (hσ : StoreOk Γ σ) (h : BigStep P s σ o) :
    o ≠ .error .typeError ∧ ∀ σ', o = .normal σ' → StoreOk Γ σ' := sorry

-- [core]
/-- A normal run leaves every variable the statement doesn't assign unchanged. -/
theorem bigStep_unchanged {P : PEnv} {s : Stmt} {σ σ' : Store} {x : Ident}
    (h : BigStep P s σ (.normal σ')) (hx : x ∉ assigns s) : σ' x = σ x := sorry

-- [core]
/-- The statement contains no procedure calls. -/
def NoCalls : Stmt → Prop
  | .call _ _ _ => False
  | .seq s₁ s₂ | .ite _ s₁ s₂ => NoCalls s₁ ∧ NoCalls s₂
  | .while _ _ s => NoCalls s
  | .skip | .assign _ _ | .assert _ => True

/-! ### Hoare logic -/

variable {P : PEnv}

-- [core]
def Hoare (P : PEnv) (pre : Assn) (s : Stmt) (post : Assn) : Prop :=
  ∀ σ o, pre σ → BigStep P s σ o → ∃ σ', o = .normal σ' ∧ post σ'

-- [core]
/-- A procedure meets its contract: from a starting store that satisfies `requires`,
    every run of its body ends normally, in a store that satisfies `ensures`. -/
def ProcCorrect (P : PEnv) (p : Proc) : Prop :=
  ∀ vs, ValsOk vs p.params → holds (callStore p vs) p.requires →
    ∀ o, BigStep P p.body (callStore p vs) o → ∃ σ', o = .normal σ' ∧ holds σ' p.ensures

-- [core]
/-- `ensures` reads only the parameters, which the body doesn't change, and the result. So it
    can be evaluated on the starting store with the result filled in. -/
theorem ensures_transfer {P : PEnv} {p : Proc} {vs : List Val} {σf : Store} (hok : ProcOk P p)
    (hb : BigStep P p.body (callStore p vs) (.normal σf)) :
    holds σf p.ensures ↔ holds (update (callStore p vs) p.result.1 (σf p.result.1)) p.ensures := sorry

-- [core]
theorem hoare_call (x f : Ident) (args : List Expr) (p : Proc) (Q : Assn) (hP : PEnvOk P)
    (hp : P f = some p) (hc : ProcCorrect P p) :
    Hoare P (fun σ => ∃ vs, evalArgs σ args = .ok vs ∧ ValsOk vs p.params ∧
        holds (callStore p vs) p.requires ∧
        ∀ r, r.ty = p.result.2 → holds (update (callStore p vs) p.result.1 r) p.ensures →
          Q (update σ x r))
      (.call x f args) Q := sorry

/-! ### Verification conditions -/

-- [core]
def wp (P : PEnv) : Stmt → Assn → Assn
  | .skip, Q => Q
  | .assign x e, Q => fun σ => ∃ v, eval σ e = .ok v ∧ Q (update σ x v)
  | .seq s₁ s₂, Q => wp P s₁ (wp P s₂ Q)
  | .ite c s₁ s₂, Q => fun σ =>
    (holds σ c ∨ isFalse σ c) ∧ (holds σ c → wp P s₁ Q σ) ∧ (isFalse σ c → wp P s₂ Q σ)
  | .assert e, Q => fun σ => holds σ e ∧ Q σ
  | .while _ inv _, _ => fun σ => holds σ inv
  | .call x f args, Q => fun σ =>
    match P f, evalArgs σ args with
    | some p, .ok vs =>
      holds (callStore p vs) p.requires ∧
      forallOfTy p.result.2 (fun r =>
        holds (update (callStore p vs) p.result.1 r) p.ensures → Q (update σ x r))
    | _, _ => False

-- [core]
def vc (P : PEnv) (ds : List (Ident × Ty)) : Stmt → Assn → Prop
  | .seq s₁ s₂, Q => vc P ds s₁ (wp P s₂ Q) ∧ vc P ds s₂ Q
  | .ite _ s₁ s₂, Q => vc P ds s₁ Q ∧ vc P ds s₂ Q
  | .while c inv s, Q =>
    vc P ds s (holds · inv) ∧
    fitsAll ds (fun σ => holds σ inv →
      (holds σ c ∨ isFalse σ c) ∧ (holds σ c → wp P s (holds · inv) σ) ∧ (isFalse σ c → Q σ))
  | _, _ => True

-- [core]
/-- The procedure's body meets its contract, given the contracts of the procedures it calls.
    Its starting stores are the ones `callStore` builds, one per choice of arguments. -/
def ProcVerified (P : PEnv) (p : Proc) : Prop :=
  vc P p.vars p.body (holds · p.ensures) ∧
  forallVals p.params (initStore p.vars)
    (fun σ => holds σ p.requires → wp P p.body (holds · p.ensures) σ)

-- [core]
structure Program where
  name : Ident
  procs : List (Ident × Proc)
  decls : List (Ident × Ty)
  requires : Expr
  ensures : Expr
  body : Stmt
  deriving Repr

-- [core]
def Program.penv (p : Program) : PEnv := fun f => p.procs.lookup f

-- [core] LANGUAGE.md §9
def checkProc (P : PEnv) (q : Proc) : Bool := sorry

-- [core] procedure names distinct, each procedure ok, and the Unit 12 checks
def Program.check (p : Program) : Bool := sorry

-- [core]
def Program.Correct (p : Program) : Prop :=
  ∀ σ, Fits p.decls σ → holds σ p.requires →
    ∀ o, BigStep p.penv p.body σ o → ∃ σ', o = .normal σ' ∧ holds σ' p.ensures

-- [core]
def Program.VCs (p : Program) : Prop :=
  (∀ q ∈ p.procs, ProcVerified p.penv q.2) ∧
  vc p.penv p.decls p.body (holds · p.ensures) ∧
  fitsAll p.decls (fun σ => holds σ p.requires → wp p.penv p.body (holds · p.ensures) σ)

-- [core]
/-- Modular soundness: each procedure is checked once, against the contracts of the
    procedures it calls, and together that makes every procedure, and the program, correct. -/
theorem vcgen_sound (p : Program) (hwf : p.check = true) (h : p.VCs) : p.Correct := sorry

-- [core]
/-- Every procedure meets its contract. -/
theorem procs_correct (p : Program) (hwf : p.check = true) (h : p.VCs) :
    ∀ f q, p.penv f = some q → ProcCorrect p.penv q := sorry

-- [study]
/-- Recursive: `r = a * b`, by repeated addition. -/
def mulProc : Proc where
  params := [("a", .int), ("b", .int)]
  locals := []
  result := ("r", .int)
  requires := .binop .ge (.var "b") (.lit (.int 0))
  ensures := .binop .eq (.var "r") (.binop .mul (.var "a") (.var "b"))
  body := .ite (.binop .eq (.var "b") (.lit (.int 0)))
    (.assign "r" (.lit (.int 0)))
    (.seq (.call "r" "mul" [.var "a", .binop .sub (.var "b") (.lit (.int 1))])
      (.assign "r" (.binop .add (.var "r") (.var "a"))))

-- [study]
def mulProgram : Program where
  name := "main"
  procs := [("mul", mulProc)]
  decls := [("t", .int)]
  requires := .lit (.bool true)
  ensures := .binop .eq (.var "t") (.lit (.int 42))
  body := .call "t" "mul" [.lit (.int 6), .lit (.int 7)]

-- [study]
theorem mulProgram_correct : mulProgram.Correct := sorry

end Boa
```

## Problems

### P1 ★: free variables [core]

Port `fv` and `eval_agree` from Unit 3. They're why a caller can check the
callee's `ensures` without seeing the callee's final store.

### P2 ★★: running and typing calls [core]

Write `evalArgs`, the `call` case of `execFuel`, and `checkStmt` with its
call case. Then do the migration, keeping the Unit 5–7 theorems (`execFuel`
monotone, sound and adequate, `bigStep_det`, `bigStep_typed`), and prove
`evalArgs_typed` and `bigStep_unchanged`.

*Hints:*

- The call case of `execFuel` follows LANGUAGE.md §9: arguments, then the
  procedure lookup and the argument count (a `typeError` if either is
  wrong), then the body, with one unit of fuel less.
- `bigStep_typed` needs `generalizing Γ` now. The body of a call runs in the
  callee's context, `ctxOf p.vars`, so the induction hypothesis for it is
  about a different context. You'll need a lemma that `callStore p vs` is
  well-typed when the arguments are, and that `ctxOf p.vars` gives the result
  variable its declared type. Both use `Nodup`.
- `bigStep_unchanged` is a short rule induction. It's what P3 uses to show
  that the parameters still hold the arguments when the body ends.

### P3 ★★: the Hoare rule for calls [core]

Prove `ensures_transfer` and `hoare_call`.

*Hints:*

- `ensures_transfer`: unfold `holds` and use `eval_agree`. Each free variable
  of `ensures` is either a parameter (unchanged by the body, and not the
  result, because the names are distinct) or the result.
- `hoare_call` needs the result's type, so that the precondition's
  `∀ r, r.ty = … → …` applies. That comes from type soundness of the
  callee's body, which is why the rule assumes `PEnvOk P`.

### P4 ★★★: modular soundness [core]

Write `checkProc` and `Program.check`, and prove `vcgen_sound` and
`procs_correct`.

*Hints:*

- Generalize your Unit 12 `wp` soundness lemma. It now assumes every
  procedure in `P` is `ProcOk` and `ProcVerified`, and the context `ds`
  must be generalized in the induction, because a callee's body runs with
  `ds := p.vars`.
- In the `call_ok` case, the run of the callee's body is a sub-derivation,
  so the induction hypothesis applies to it. That's the whole reason
  recursion is fine. The facts the hypothesis needs come from
  `ProcVerified`. Its second part is `forallVals` over the parameters only,
  from `initStore p.vars`, so you'll want
  `forallVals ps σ₀ F ↔ ∀ vs, ValsOk vs ps → F (bindParams ps vs σ₀)`.
- The Unit 12 lemma that runs keep stores fitting needs a call case. The
  result's type comes from `bigStep_typed`.
- `p.penv f = some q` means `(f, q) ∈ p.procs`, and then `Program.check` and
  `Program.VCs` say what you need about `q`.

The grader runs your `boa_vc` on programs with procedures of its own.

### P5 ★★: a recursive procedure [study]

Verify `mulProgram`, in one line.

*Questions to think about:* `mul`'s contract requires `b >= 0`. What goes
wrong if `main` calls `mul(6, -1)` instead? Does `boa_vc` still succeed,
and should it? Then try a procedure whose body only calls itself, with
`ensures false`.

### Challenge: compiling calls [study, ungraded]

Extend the BVM with `call` and `ret` instructions and a call stack of
frames, compile procedures, and extend `compile_normal` to programs with
calls.

## Submitting

Commit, then click **Submit HEAD**.
