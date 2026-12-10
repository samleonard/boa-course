# Assignment 10: Compiling Boa to the BVM

This is a two-week unit. You'll write the compiler from Boa statements to BVM
code, and prove it correct: every run that ends is matched by a machine run
that ends in the same state, or fails with the same error. LANGUAGE.md §7 is
the reference for the machine.

## Setting up

Put this unit's work in a new module, for example `Boa/BVM.lean`, that
imports your Unit 9 module, and import it from `Boa.lean`.

## Required interface

As before, names, argument order and types must match exactly. The machine
(everything from `Instr` to `encStore`) and `CodeAt` are given in full: they
are the specification, so copy them as they are.

```lean
namespace Boa

-- [core] the machine, LANGUAGE.md §7
inductive Instr where
  | push (n : Int) | load (x : Ident) | store (x : Ident)
  | add | sub | mul | div | mod | neg
  | not | eq | lt | le
  | jmp (k : Int) | jz (k : Int) | jnz (k : Int)
  | fail
  deriving Repr, DecidableEq

structure MState where
  pc : Int
  stack : List Int
  store : Ident → Int

inductive StepResult where
  | next (m : MState)
  | error (err : Error)
  | stuck

def mupdate (st : Ident → Int) (x : Ident) (n : Int) : Ident → Int :=
  fun y => if y = x then n else st y

def boolInt (b : Bool) : Int := if b then 1 else 0

/-- What instruction `i` does in state `m`, wherever it is. -/
def exec1 (i : Instr) (m : MState) : StepResult :=
  let nxt (stk : List Int) : StepResult := .next ⟨m.pc + 1, stk, m.store⟩
  let jump (k : Int) (stk : List Int) : StepResult := .next ⟨m.pc + 1 + k, stk, m.store⟩
  match i, m.stack with
  | .push n, s => nxt (n :: s)
  | .load x, s => nxt (m.store x :: s)
  | .store x, v :: s => .next ⟨m.pc + 1, s, mupdate m.store x v⟩
  | .add, b :: a :: s => nxt ((a + b) :: s)
  | .sub, b :: a :: s => nxt ((a - b) :: s)
  | .mul, b :: a :: s => nxt ((a * b) :: s)
  | .div, b :: a :: s => if b = 0 then .error .divByZero else nxt (a.fdiv b :: s)
  | .mod, b :: a :: s => if b = 0 then .error .divByZero else nxt (a.fmod b :: s)
  | .neg, a :: s => nxt ((-a) :: s)
  | .not, a :: s => nxt (boolInt (a == 0) :: s)
  | .eq, b :: a :: s => nxt (boolInt (a == b) :: s)
  | .lt, b :: a :: s => nxt (boolInt (decide (a < b)) :: s)
  | .le, b :: a :: s => nxt (boolInt (decide (a ≤ b)) :: s)
  | .jmp k, s => jump k s
  | .jz k, a :: s => if a = 0 then jump k s else nxt s
  | .jnz k, a :: s => if a ≠ 0 then jump k s else nxt s
  | .fail, _ => .error .assertFail
  | _, _ => .stuck

/-- One step. Halting (`pc = code.length`) is not a step: `step` is `stuck` there. -/
def step (code : List Instr) (m : MState) : StepResult :=
  if m.pc < 0 then .stuck else
  match code[m.pc.toNat]? with
  | some i => exec1 i m
  | none => .stuck

def MStep (code : List Instr) (m m' : MState) : Prop := step code m = .next m'

inductive MResult where
  | halted (m : MState)
  | error (err : Error)
  | stuck
  | outOfFuel

def runFuel (code : List Instr) : Nat → MState → MResult
  | 0, _ => .outOfFuel
  | n + 1, m =>
    if m.pc = code.length then .halted m else
    match step code m with
    | .next m' => runFuel code n m'
    | .error err => .error err
    | .stuck => .stuck

def Val.enc : Val → Int
  | .int n => n
  | .bool b => boolInt b

def encStore (σ : Store) : Ident → Int := fun x => (σ x).enc

-- [core]
def compileExpr : Expr → List Instr := sorry
-- [core]
def compile : Stmt → List Instr := sorry

-- [core] `c` sits in `code` starting at `pc`
def CodeAt (code : List Instr) (pc : Int) (c : List Instr) : Prop :=
  ∃ pre post, code = pre ++ c ++ post ∧ (pre.length : Int) = pc

-- [core]
theorem compileExpr_ok {code : List Instr} {σ : Store} (e : Expr) :
    ∀ {pc : Int} {stk : List Int} {v : Val}, CodeAt code pc (compileExpr e) →
      eval σ e = .ok v →
      Star (MStep code) ⟨pc, stk, encStore σ⟩
        ⟨pc + (compileExpr e).length, v.enc :: stk, encStore σ⟩ := sorry
-- [core]
theorem compileExpr_err {code : List Instr} {σ : Store} (e : Expr) :
    ∀ {pc : Int} {stk : List Int} {err : Error}, CodeAt code pc (compileExpr e) →
      eval σ e = .error err → err ≠ .typeError →
      ∃ m, Star (MStep code) ⟨pc, stk, encStore σ⟩ m ∧ step code m = .error err := sorry

-- [core]
theorem compile_normal (s : Stmt) (σ σ' : Store) (h : BigStep s σ (.normal σ')) :
    Star (MStep (compile s)) ⟨0, [], encStore σ⟩ ⟨(compile s).length, [], encStore σ'⟩ := sorry
-- [core]
theorem compile_error (s : Stmt) (σ : Store) (err : Error) (h : BigStep s σ (.error err))
    (herr : err ≠ .typeError) :
    ∃ m, Star (MStep (compile s)) ⟨0, [], encStore σ⟩ m ∧ step (compile s) m = .error err := sorry

-- [study] (challenge)
theorem compile_diverges (s : Stmt) (σ : Store) (h : ∀ o, ¬ BigStep s σ o) (n : Nat) :
    runFuel (compile s) n ⟨0, [], encStore σ⟩ = .outOfFuel := sorry

end Boa
```

A few things about the machine:

- `step` finds the instruction at `pc` and `exec1` does what it says. The
  split makes "the instruction at this position does this" a one-line lemma
  for code at an offset.
- Halting isn't a step. At `pc = code.length` there's no instruction, so
  `step` is `stuck`, and `runFuel` checks for the end before stepping.
- `Val.enc` encodes values as integers, with booleans as `0` and `1`.
  `encStore` encodes a whole store.

## Problems

### P1 ★: the compiler [core]

Write `compileExpr` and `compile`. The compiled code for an expression pushes
the encoded value of the expression, leaving the rest of the stack alone. The
compiled code for a statement leaves the stack as it found it.

- `!=`, `>` and `>=` have no instructions of their own. Use the ones there
  are, for example `a > b` as `not (a <= b)`.
- `and` and `or` must **short-circuit**: `false and (1 / 0)` is `false`, and
  the division never runs. Compile them with jumps.
- `if`, `while` and `assert` compile to jumps too, as in the lecture.
  `assert e` fails with `fail` when `e` is false.
- Invariants are ignored.

The tests run your compiled code on the machine and compare the results with
the semantics.

### P2 ★★: expressions [core]

Prove `compileExpr_ok` and `compileExpr_err`.

*Hints:*

- Induction on `e`. For each operator, write a lemma about its instructions
  alone: from a stack holding the encoded operands, they leave the encoded
  result, given `evalBinOp op va vb = .ok v`. Case on the operator and the
  values. The two-instruction operators take two steps.
- You'll need to take `eval σ (.binop op a b) = .ok v` apart. A lemma such as
  `eval σ (.binop op a b) = .ok v ↔ ∃ va vb, eval σ a = .ok va ∧ …` makes
  every case easier.
- Most of the work is `pc` arithmetic. State each machine step with its target
  state written out, and let `omega` show that two ways of writing a `pc`
  agree. The lecture's `step_at`, `CodeAt.cast` and `star_eq` are the
  pattern.
- Where does `compileExpr_ok` use the fact that `eval` checks the kinds of
  values? Find the case that would fail if `eval` treated `7 and true` as
  `true`.

### P3 ★★★: statements, normal runs [core]

Prove `compile_normal`.

*Hint:* prove a version for code at any offset and any stack first, by rule
induction on the run, then specialize it. Follow the lecture's `comp_ok`.

### P4 ★★: statements, errors [core]

Prove `compile_error`.

*Hint:* rule induction again. The cases where something runs before the error
(`seq_normal`, `while_true`, and the branches of `if`) use P3's general
version for the part that finishes.

*Question to think about:* why does this theorem need `err ≠ .typeError`,
when P3 needs nothing about types?

### P5 ★★★: divergence [study] (challenge)

Prove `compile_diverges`: if a statement has no outcome, its compiled code
never halts, never fails and never gets stuck.

*Hints:* this doesn't follow from P3 and P4, which only talk about runs that
end. One route: show that from any machine state that "matches" a source
configuration in Unit 9's small-step semantics, the machine takes at least one
step and reaches a state that matches a later configuration. Defining
"matches" is most of the work, and the `seq` case (a source configuration
whose code is spread over the machine program) is the hard part. Final
project 4 continues this.

## Submitting

Commit, then click **Submit HEAD**.
