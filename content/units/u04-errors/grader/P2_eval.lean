-- title: Evaluation with errors: `eval`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

-- Except has no built-in ==, so the tests compare results with this.
def same : Except Error Val → Except Error Val → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def okInt (n : Int) : Except Error Val := .ok (.int n)
def okBool (b : Bool) : Except Error Val := .ok (.bool b)
def err (e : Error) : Except Error Val := .error e

def σ : Store := fun x => if x = "x" then .int 5 else if x = "b" then .bool true else .int 0

def n (k : Int) : Expr := lit (.int k)
def t : Expr := lit (.bool true)
def f : Expr := lit (.bool false)
def divz : Expr := binop .div (n 1) (n 0)

#guard same (eval σ (var "x")) (okInt 5)
#guard same (eval σ (var "b")) (okBool true)
#guard same (eval σ (var "unset")) (okInt 0)
#guard same (eval σ (binop .add (var "x") (n 1))) (okInt 6)
#guard same (eval σ (unop .neg (binop .mul (var "x") (n 2)))) (okInt (-10))
#guard same (eval σ (binop .lt (var "x") (n 7))) (okBool true)
#guard same (eval σ divz) (err .divByZero)
#guard same (eval σ (binop .add t (n 1))) (err .typeError)
-- errors propagate
#guard same (eval σ (unop .neg divz)) (err .divByZero)
#guard same (eval σ (binop .add (n 1) divz)) (err .divByZero)
-- left to right: the first error wins
#guard same (eval σ (binop .add divz (binop .add t (n 1)))) (err .divByZero)
#guard same (eval σ (binop .add (binop .add t (n 1)) divz)) (err .typeError)
-- operands are evaluated before the operator is applied
#guard same (eval σ (binop .add t divz)) (err .divByZero)
-- short-circuiting
#guard same (eval σ (.and f divz)) (okBool false)
#guard same (eval σ (.or t divz)) (okBool true)
#guard same (eval σ (.and t divz)) (err .divByZero)
#guard same (eval σ (.or f divz)) (err .divByZero)
#guard same (eval σ (.and t f)) (okBool false)
#guard same (eval σ (.and t t)) (okBool true)
#guard same (eval σ (.or f f)) (okBool false)
#guard same (eval σ (.or f (var "b"))) (okBool true)
-- and/or take and return booleans only
#guard same (eval σ (.and (n 1) t)) (err .typeError)
#guard same (eval σ (.and t (n 1))) (err .typeError)
#guard same (eval σ (.or f (n 0))) (err .typeError)
#guard same (eval σ (.and f (n 1))) (okBool false)
