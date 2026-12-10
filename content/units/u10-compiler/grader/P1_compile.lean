-- title: The compiler: `compileExpr` and `compile`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

-- Run compiled code and read variables back from the machine.
def machine (s : Stmt) (σ : Store) : String :=
  match runFuel (compile s) 100000 ⟨0, [], encStore σ⟩ with
  | .halted m => if m.stack = [] then "ok" else "halted with a nonempty stack"
  | .error e => s!"{repr e}"
  | .stuck => "stuck"
  | .outOfFuel => "out of fuel"

def machineVar (s : Stmt) (σ : Store) (x : Ident) : Option Int :=
  match runFuel (compile s) 100000 ⟨0, [], encStore σ⟩ with
  | .halted m => if m.stack = [] then some (m.store x) else none
  | _ => none

-- Expressions: evaluate into "r".
def ev (e : Expr) (σ : Store) : Option Int := machineVar (.assign "r" e) σ "r"

def n (k : Int) : Expr := lit (.int k)
def bl (b : Bool) : Expr := lit (.bool b)
def σ₀ : Store := fun x =>
  if x = "a" then .int 7 else if x = "b" then .int (-2) else if x = "t" then .bool true
  else if x = "f" then .bool false else .int 0

#guard ev (binop .add (var "a") (n 5)) σ₀ == some 12
#guard ev (binop .sub (var "a") (var "b")) σ₀ == some 9
#guard ev (binop .mul (var "a") (var "b")) σ₀ == some (-14)
#guard ev (binop .div (n (-7)) (n 2)) σ₀ == some (-4)
#guard ev (binop .mod (n (-7)) (n 2)) σ₀ == some 1
#guard ev (binop .mod (n 7) (n (-2))) σ₀ == some (-1)
#guard ev (unop .neg (var "b")) σ₀ == some 2
#guard ev (unop .not (var "t")) σ₀ == some 0
#guard ev (binop .eq (var "a") (n 7)) σ₀ == some 1
#guard ev (binop .eq (var "t") (var "f")) σ₀ == some 0
#guard ev (binop .ne (var "a") (n 7)) σ₀ == some 0
#guard ev (binop .ne (var "t") (var "f")) σ₀ == some 1
#guard ev (binop .lt (var "b") (var "a")) σ₀ == some 1
#guard ev (binop .le (var "a") (var "a")) σ₀ == some 1
#guard ev (binop .gt (var "b") (var "a")) σ₀ == some 0
#guard ev (binop .gt (var "a") (var "b")) σ₀ == some 1
#guard ev (binop .ge (var "a") (var "a")) σ₀ == some 1
#guard ev (binop .ge (var "b") (var "a")) σ₀ == some 0
#guard ev (Expr.and (var "t") (binop .lt (n 1) (n 2))) σ₀ == some 1
#guard ev (Expr.and (var "t") (var "f")) σ₀ == some 0
#guard ev (Expr.or (var "f") (var "t")) σ₀ == some 1
#guard ev (Expr.or (var "f") (var "f")) σ₀ == some 0
-- short-circuiting: the division never runs
#guard ev (Expr.and (var "f") (binop .eq (binop .div (n 1) (n 0)) (n 0))) σ₀ == some 0
#guard ev (Expr.or (var "t") (binop .eq (binop .div (n 1) (n 0)) (n 0))) σ₀ == some 1
-- errors
#guard machine (.assign "r" (binop .div (var "a") (n 0))) σ₀ == "Boa.Error.divByZero"
#guard machine (.assign "r" (Expr.and (var "t") (binop .eq (binop .mod (n 1) (n 0)) (n 0)))) σ₀
  == "Boa.Error.divByZero"

-- Statements.
-- i := 0; s := 0; while i < a { i := i + 1; s := s + i }
def sumLoop : Stmt :=
  .seq (.assign "i" (n 0)) (.seq (.assign "s" (n 0))
    (.while (binop .lt (var "i") (var "a")) (bl true)
      (.seq (.assign "i" (binop .add (var "i") (n 1)))
            (.assign "s" (binop .add (var "s") (var "i"))))))

#guard machineVar sumLoop σ₀ "s" == some 28
#guard machineVar sumLoop σ₀ "i" == some 7
#guard machineVar (.ite (binop .lt (var "a") (n 0)) (.assign "r" (n 1)) (.assign "r" (n 2))) σ₀ "r"
  == some 2
#guard machineVar (.ite (var "t") (.assign "r" (n 1)) (.assign "r" (n 2))) σ₀ "r" == some 1
#guard machineVar (.ite (var "t") .skip .skip) σ₀ "a" == some 7
#guard machineVar (.seq (.assert (var "t")) (.assign "r" (n 3))) σ₀ "r" == some 3
#guard machineVar (.while (var "f") (bl true) (.assign "r" (n 1))) σ₀ "r" == some 0
#guard machine (.seq (.assert (var "f")) (.assign "r" (n 3))) σ₀ == "Boa.Error.assertFail"
#guard machine (.while (binop .lt (n 0) (var "a"))  (bl true)
  (.seq (.assign "a" (binop .sub (var "a") (n 1))) (.assign "r" (binop .div (n 10) (var "a"))))) σ₀
  == "Boa.Error.divByZero"
#guard machine (.while (bl true) (bl true) .skip) σ₀ == "out of fuel"
