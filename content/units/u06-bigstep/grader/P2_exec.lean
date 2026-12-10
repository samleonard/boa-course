-- title: Running statements: `exec`, `exec_sound` and `exec_complete`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr Stmt

-- Outcomes hold stores, which can't be compared with ==, so the tests look inside.
def valAt : Outcome → Ident → Option Val
  | .normal σ, x => some (σ x)
  | .error _, _ => none

def errOf : Outcome → Option Error
  | .error e => some e
  | .normal _ => none

def n (k : Int) : Expr := lit (.int k)
def σ₀ : Store := fun x => if x = "x" then .int 5 else if x = "b" then .bool true else .int 0

#guard valAt (exec skip σ₀) "x" == some (.int 5)
#guard valAt (exec (assign "x" (binop .add (var "x") (n 1))) σ₀) "x" == some (.int 6)
#guard valAt (exec (assign "y" (n 7)) σ₀) "x" == some (.int 5)
#guard valAt (exec (seq (assign "x" (n 1)) (assign "y" (binop .mul (var "x") (n 10)))) σ₀) "y"
  == some (.int 10)
-- assignments happen in order
#guard valAt (exec (seq (assign "x" (n 1)) (assign "x" (n 2))) σ₀) "x" == some (.int 2)
#guard valAt (exec (Stmt.ite (var "b") (assign "y" (n 1)) (assign "y" (n 2))) σ₀) "y" == some (.int 1)
#guard valAt (exec (Stmt.ite (unop .not (var "b")) (assign "y" (n 1)) (assign "y" (n 2))) σ₀) "y"
  == some (.int 2)
#guard valAt (exec (assert (binop .lt (n 1) (var "x"))) σ₀) "x" == some (.int 5)
-- errors
#guard errOf (exec (assign "x" (binop .div (n 1) (n 0))) σ₀) == some .divByZero
#guard errOf (exec (assert (binop .lt (var "x") (n 1))) σ₀) == some .assertFail
#guard errOf (exec (assert (var "x")) σ₀) == some .typeError
#guard errOf (exec (Stmt.ite (var "x") skip skip) σ₀) == some .typeError
#guard errOf (exec (Stmt.ite (binop .div (n 1) (n 0)) skip skip) σ₀) == some .divByZero
#guard errOf (exec (assert (binop .add (var "b") (n 1))) σ₀) == some .typeError
-- an error stops the sequence
#guard errOf (exec (seq (assert (lit (.bool false))) (assign "x" (binop .div (n 1) (n 0)))) σ₀)
  == some .assertFail
#guard errOf (exec (seq (assign "x" (n 0)) (assign "y" (binop .div (n 1) (var "x")))) σ₀)
  == some .divByZero

theorem check_exec_sound : ∀ (s : Stmt) (σ : Store), BigStep s σ (exec s σ) :=
  @exec_sound

theorem check_exec_complete :
    ∀ (s : Stmt) (σ : Store) (o : Outcome), BigStep s σ o → exec s σ = o :=
  @exec_complete

#print axioms check_exec_sound
#print axioms check_exec_complete
