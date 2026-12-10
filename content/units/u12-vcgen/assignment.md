# Assignment 12: Verification-condition generation

You'll build the verifier: prove that the VC generator is sound, write a
tactic that proves VCs automatically, and use it to verify programs. After
this unit, verifying an annotated Boa program is one line.

## Setting up

Put this unit's work in a new module, for example `Boa/VCGen.lean`, that
imports your Unit 11 module, and the example programs in another, for example
`Boa/VCGenEx.lean`. Import both from `Boa.lean`.

## Required interface

As before, names, argument order and types must match exactly. The
definitions are given in full, apart from `Program.check`. They're the
design described in the lecture, and the automation depends on their exact
shape.

```lean
namespace Boa

-- [core] Boa conditions as Lean propositions. Mark them @[simp].
section
variable (σ : Store) (a b : Expr)
-- [core]
@[simp] theorem holds_and : holds σ (.and a b) ↔ holds σ a ∧ holds σ b := sorry
-- [core]
@[simp] theorem isFalse_and : isFalse σ (.and a b) ↔ isFalse σ a ∨ (holds σ a ∧ isFalse σ b) := sorry
-- [core]
@[simp] theorem holds_or : holds σ (.or a b) ↔ holds σ a ∨ (isFalse σ a ∧ holds σ b) := sorry
-- [core]
@[simp] theorem isFalse_or : isFalse σ (.or a b) ↔ isFalse σ a ∧ isFalse σ b := sorry
-- [core]
@[simp] theorem holds_not : holds σ (.unop .not a) ↔ isFalse σ a := sorry
-- [core]
@[simp] theorem isFalse_not : isFalse σ (.unop .not a) ↔ holds σ a := sorry
-- [core]
@[simp] theorem holds_binop (op : BinOp) :
    holds σ (.binop op a b) ↔ eval σ (.binop op a b) = .ok (.bool true) := sorry
-- [core]
@[simp] theorem isFalse_binop (op : BinOp) :
    isFalse σ (.binop op a b) ↔ eval σ (.binop op a b) = .ok (.bool false) := sorry
-- [core]
@[simp] theorem holds_lit (v : Val) : holds σ (.lit v) ↔ v = .bool true := sorry
-- [core]
@[simp] theorem isFalse_lit (v : Val) : isFalse σ (.lit v) ↔ v = .bool false := sorry
-- [core]
@[simp] theorem holds_var (x : Ident) : holds σ (.var x) ↔ σ x = .bool true := sorry
-- [core]
@[simp] theorem isFalse_var (x : Ident) : isFalse σ (.var x) ↔ σ x = .bool false := sorry
end

-- [core]
def ctxOf (ds : List (Ident × Ty)) : Ctx := fun x => ds.lookup x

-- [core]
/-- Declared names have their declared type; every other name is `int 0`. -/
def Fits (ds : List (Ident × Ty)) (σ : Store) : Prop :=
  ∀ x, match ds.lookup x with
    | some τ => (σ x).ty = τ
    | none => σ x = .int 0

-- [core]
def forallOfTy : Ty → (Val → Prop) → Prop
  | .int, F => ∀ n : Int, F (.int n)
  | .bool, F => ∀ b : Bool, F (.bool b)

-- [core]
def forallVals : List (Ident × Ty) → Store → (Store → Prop) → Prop
  | [], σ, F => F σ
  | (x, τ) :: ds, σ, F => forallOfTy τ (fun v => forallVals ds (update σ x v) F)

-- [core]
/-- "For every store that fits `ds`", in a form `simp` unfolds into one variable per name. -/
def fitsAll (ds : List (Ident × Ty)) (F : Store → Prop) : Prop :=
  forallVals ds (fun _ => .int 0) F

-- [core]
theorem fitsAll_iff (ds : List (Ident × Ty)) (h : (ds.map Prod.fst).Nodup) (F : Store → Prop) :
    fitsAll ds F ↔ ∀ σ, Fits ds σ → F σ := sorry

-- [core]
def wp : Stmt → Assn → Assn
  | .skip, Q => Q
  | .assign x e, Q => fun σ => ∃ v, eval σ e = .ok v ∧ Q (update σ x v)
  | .seq s₁ s₂, Q => wp s₁ (wp s₂ Q)
  | .ite c s₁ s₂, Q => fun σ =>
    (holds σ c ∨ isFalse σ c) ∧ (holds σ c → wp s₁ Q σ) ∧ (isFalse σ c → wp s₂ Q σ)
  | .assert e, Q => fun σ => holds σ e ∧ Q σ
  | .while _ inv _, _ => fun σ => holds σ inv

-- [core]
def vc (ds : List (Ident × Ty)) : Stmt → Assn → Prop
  | .seq s₁ s₂, Q => vc ds s₁ (wp s₂ Q) ∧ vc ds s₂ Q
  | .ite _ s₁ s₂, Q => vc ds s₁ Q ∧ vc ds s₂ Q
  | .while c inv s, Q =>
    vc ds s (holds · inv) ∧
    fitsAll ds (fun σ => holds σ inv →
      (holds σ c ∨ isFalse σ c) ∧ (holds σ c → wp s (holds · inv) σ) ∧ (isFalse σ c → Q σ))
  | _, _ => True

-- [core]
structure Program where
  name : Ident
  decls : List (Ident × Ty)
  requires : Expr
  ensures : Expr
  body : Stmt
  deriving Repr

-- [core] LANGUAGE.md §5 well-formedness
def Program.check (p : Program) : Bool := sorry

-- [core]
def Program.Correct (p : Program) : Prop :=
  ∀ σ, Fits p.decls σ → holds σ p.requires →
    ∀ o, BigStep p.body σ o → ∃ σ', o = .normal σ' ∧ holds σ' p.ensures

-- [core]
def Program.VCs (p : Program) : Prop :=
  vc p.decls p.body (holds · p.ensures) ∧
  fitsAll p.decls (fun σ => holds σ p.requires → wp p.body (holds · p.ensures) σ)

-- [core]
theorem vcgen_sound (p : Program) (hwf : p.check = true) (h : p.VCs) : p.Correct := sorry

-- [study]
def sumProgram : Program where
  name := "sum"
  decls := [("n", .int), ("i", .int), ("s", .int)]
  requires := .binop .ge (.var "n") (.lit (.int 0))
  ensures := .binop .eq (.binop .mul (.lit (.int 2)) (.var "s"))
    (.binop .mul (.var "n") (.binop .add (.var "n") (.lit (.int 1))))
  body := sumProg
-- [study]
theorem sumProgram_correct : sumProgram.Correct := sorry

-- [study]
def swapProgram : Program where
  name := "swap"
  decls := [("x", .int), ("y", .int), ("t", .int), ("x0", .int), ("y0", .int)]
  requires := .and (.binop .eq (.var "x") (.var "x0")) (.binop .eq (.var "y") (.var "y0"))
  ensures := .and (.binop .eq (.var "x") (.var "y0")) (.binop .eq (.var "y") (.var "x0"))
  body := swapProg
-- [study]
theorem swapProgram_correct : swapProgram.Correct := sorry

-- [study]
def maxProgram : Program where
  name := "max"
  decls := [("x", .int), ("y", .int), ("m", .int)]
  requires := .lit (.bool true)
  ensures := .and (.and (.binop .ge (.var "m") (.var "x")) (.binop .ge (.var "m") (.var "y")))
    (.or (.binop .eq (.var "m") (.var "x")) (.binop .eq (.var "m") (.var "y")))
  body := maxProg
-- [study]
theorem maxProgram_correct : maxProgram.Correct := sorry

-- [study]
def divProgram : Program where
  name := "div"
  decls := [("x", .int), ("y", .int), ("q", .int), ("r", .int)]
  requires := .and (.binop .ge (.var "x") (.lit (.int 0))) (.binop .gt (.var "y") (.lit (.int 0)))
  ensures := .and (.binop .eq (.var "x") (.binop .add (.binop .mul (.var "q") (.var "y")) (.var "r")))
    (.and (.binop .le (.lit (.int 0)) (.var "r")) (.binop .lt (.var "r") (.var "y")))
  body := .seq (.assign "q" (.lit (.int 0))) (.seq (.assign "r" (.var "x"))
    (.while (.binop .ge (.var "r") (.var "y"))
      (.and (.binop .eq (.var "x") (.binop .add (.binop .mul (.var "q") (.var "y")) (.var "r")))
        (.and (.binop .le (.lit (.int 0)) (.var "r")) (.binop .gt (.var "y") (.lit (.int 0)))))
      (.seq (.assign "r" (.binop .sub (.var "r") (.var "y")))
            (.assign "q" (.binop .add (.var "q") (.lit (.int 1)))))))
-- [study]
theorem divProgram_correct : divProgram.Correct := sorry

end Boa
```

## Problems

### P1 ★★: assertions and stores [core]

Prove the twelve `holds`/`isFalse` lemmas, and mark them `@[simp]`. Then
prove `fitsAll_iff`.

*Hints:*

- These lemmas exist so that the VCs never unfold `eval` on `and` and `or`,
  but their **proofs** can unfold it. Case on `eval σ a` and
  `eval σ b`, all the way down to the values, and let `simp` finish each
  case. If your `eval` is written with `do`, a lemma that states
  `eval σ (.and a b)` as a plain `match` on `eval σ a` makes this easier.
- `fitsAll_iff` needs a more general statement to induct on: `forallVals`
  with any base store `σ₀`, and "fits" meaning undeclared names agree with
  `σ₀`. Induct on the list, generalizing `σ₀`. The cons case needs the
  name to be absent from the rest of the list, which is what `Nodup` is for.
- `forallOfTy τ F ↔ ∀ v, v.ty = τ → F v` is a useful first lemma.

### P2 ★: well-formed programs [core]

Write `Program.check`. A program is well-formed if its declared names are
distinct, `requires` and `ensures` are `bool`s, and the body type-checks, all
in the context `ctxOf p.decls`.

*Hint:* `List.Nodup` is decidable, so `decide` turns it into a `Bool`.

### P3 ★★★: soundness [core]

Prove `vcgen_sound`.

*Hints:*

- The main lemma: for a run `BigStep s σ o` of a well-typed statement from a
  store that fits, if `vc ds s Q` and `wp s Q σ`, then `o` is `normal σ'`
  with `Q σ'`. Rule induction on the run, generalizing `Q`.
- The loop cases use `fitsAll_iff` to turn the side condition into a fact
  about the current store. That needs the current store to fit, so you need
  a second lemma: a normal run of a well-typed statement from a store that
  fits ends in a store that fits. Your Unit 5 `eval_typed` gives the type of
  each assigned value.
- `Program.check` gives you `Nodup`, the typing of the body (by
  `checkStmt_sound`), and nothing else is needed.

### P4 ★★: the `boa_vc` tactic [core]

Write a tactic `boa_vc`, optionally followed by names of definitions to
unfold (the program's), that proves a program's VCs. It should:

1. unfold the given names;
2. `simp` with the definitions of `Program.VCs`, `vc`, `wp`, `fitsAll`,
   `forallVals` and `forallOfTy`, with the arithmetic parts of your `eval`,
   and with `update`, but **not** with `holds` or `isFalse` (the `@[simp]`
   lemmas from P1 handle those);
3. finish with `grind`.

It's used like this:

```
theorem sumProgram_correct : sumProgram.Correct :=
  vcgen_sound _ (by decide) (by boa_vc sumProgram sumProg sumInv)
```

*Hint:* a `syntax` declaration and a `macro_rules`. The names can be
`ident`s, passed on to `simp only [$[$ids:ident],*]`. Wrap that in `try`,
so `boa_vc` with no names works.

The grader runs your tactic on programs of its own.

### P5 ★★: verified programs [study]

Prove the four programs correct, each with one line. They're the Unit 11
programs, with specifications written in Boa. Swap uses extra variables,
`x0` and `y0`, that the program never changes, because there's no `old(x)`.

*Questions to think about:* what are the VCs of `swapProgram`, after
`simp`? Why can't GCD be done this way? (What would its `ensures` say?)

### Challenge: total correctness [study, ungraded]

Add a `decreases` expression to loops, and extend `vc` so that the body must
decrease it while keeping it non-negative. Prove that a verified program
terminates: for every starting store, some outcome exists. One route is to
show `execFuel` returns `some` for large enough fuel.

## Submitting

Commit, then click **Submit HEAD**.
