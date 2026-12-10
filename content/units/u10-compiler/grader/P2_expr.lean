-- title: Expressions: `compileExpr_ok` and `compileExpr_err`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

-- The machine and `CodeAt` must be exactly the ones in the assignment.
example : ∀ code m, step code m =
    if m.pc < 0 then .stuck else
    match code[m.pc.toNat]? with
    | some i => exec1 i m
    | none => .stuck := fun _ _ => rfl
example : ∀ code m m', MStep code m m' = (step code m = .next m') := fun _ _ _ => rfl
example : ∀ code pc c, CodeAt code pc c = ∃ pre post, code = pre ++ c ++ post ∧ (pre.length : Int) = pc :=
  fun _ _ _ => rfl
example : ∀ σ x, encStore σ x = (σ x).enc := fun _ _ => rfl
example : ∀ n, (Val.int n).enc = n := fun _ => rfl
example : (Val.bool true).enc = 1 := rfl
example : (Val.bool false).enc = 0 := rfl
example : ∀ pc stk st, exec1 .add ⟨pc, 3 :: 4 :: stk, st⟩ = .next ⟨pc + 1, 7 :: stk, st⟩ :=
  fun _ _ _ => rfl
example : ∀ pc stk st k, exec1 (.jz k) ⟨pc, 0 :: stk, st⟩ = .next ⟨pc + 1 + k, stk, st⟩ :=
  fun _ _ _ _ => rfl
example : ∀ pc stk st, exec1 .div ⟨pc, 0 :: 4 :: stk, st⟩ = .error .divByZero := fun _ _ _ => rfl

theorem check_ok :
    ∀ {code : List Instr} {σ : Store} (e : Expr) {pc : Int} {stk : List Int} {v : Val},
      CodeAt code pc (compileExpr e) → eval σ e = .ok v →
      Star (MStep code) ⟨pc, stk, encStore σ⟩ ⟨pc + (compileExpr e).length, v.enc :: stk, encStore σ⟩ :=
  @compileExpr_ok

theorem check_err :
    ∀ {code : List Instr} {σ : Store} (e : Expr) {pc : Int} {stk : List Int} {err : Error},
      CodeAt code pc (compileExpr e) → eval σ e = .error err → err ≠ .typeError →
      ∃ m, Star (MStep code) ⟨pc, stk, encStore σ⟩ m ∧ step code m = .error err :=
  @compileExpr_err

#print axioms check_ok
#print axioms check_err
