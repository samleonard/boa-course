-- title: `simplify` and `eval_simplify`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

def n (k : Int) : Expr := lit (.int k)
def t : Expr := lit (.bool true)
def f : Expr := lit (.bool false)

#guard simplify (binop .add (n 1) (binop .mul (n 2) (n 3))) == n 7
#guard simplify (binop .add (var "x") (binop .mul (n 2) (n 3))) == binop .add (var "x") (n 6)
#guard simplify (unop .neg (n 4)) == n (-4)
#guard simplify (binop .lt (n 1) (n 2)) == t
#guard simplify (unop .not (binop .eq (n 1) (n 2))) == t
#guard simplify (binop .div (n (-7)) (n 2)) == n (-4)
-- operations that fail are left alone
#guard simplify (binop .div (n 1) (n 0)) == binop .div (n 1) (n 0)
#guard simplify (binop .add (n 1) (binop .div (n 1) (n 0))) == binop .add (n 1) (binop .div (n 1) (n 0))
#guard simplify (binop .mul (binop .div (n 1) (n 0)) (n 0)) == binop .mul (binop .div (n 1) (n 0)) (n 0)
#guard simplify (binop .add t (n 1)) == binop .add t (n 1)
#guard simplify (unop .neg t) == unop .neg t
-- short-circuiting
#guard simplify (.and f (var "x")) == f
#guard simplify (.and (binop .lt (n 2) (n 1)) (binop .div (n 1) (n 0))) == f
#guard simplify (.or t (var "x")) == t
#guard simplify (.or (unop .not f) (var "x")) == t
-- but not the other way round: true and e is not e
#guard simplify (.and t (var "x")) == .and t (var "x")
#guard simplify (.or f (var "x")) == .or f (var "x")
-- folding still happens inside and/or
#guard simplify (.and (var "b") (binop .lt (n 1) (n 2))) == .and (var "b") t
-- Unit 1 rules that are wrong for these expressions
#guard simplify (binop .add t (n 0)) == binop .add t (n 0)
#guard simplify (binop .add (var "x") (n 0)) == binop .add (var "x") (n 0)
#guard simplify (binop .add (n 0) (var "x")) == binop .add (n 0) (var "x")
#guard simplify (binop .sub (var "x") (n 0)) == binop .sub (var "x") (n 0)
#guard simplify (binop .mul (var "x") (n 1)) == binop .mul (var "x") (n 1)
#guard simplify (binop .mul (n 1) (var "x")) == binop .mul (n 1) (var "x")
#guard simplify (binop .mul (var "x") (n 0)) == binop .mul (var "x") (n 0)
#guard simplify (binop .mul (n 0) (var "x")) == binop .mul (n 0) (var "x")
#guard simplify (binop .mul (n 0) (binop .div (n 1) (n 0))) == binop .mul (n 0) (binop .div (n 1) (n 0))
#guard simplify (unop .neg (unop .neg (var "x"))) == unop .neg (unop .neg (var "x"))
#guard simplify (unop .neg (unop .neg t)) == unop .neg (unop .neg t)

theorem check_eval_simplify :
    ∀ (σ : Store) (e : Expr), eval σ (simplify e) = eval σ e :=
  @eval_simplify

#print axioms check_eval_simplify
