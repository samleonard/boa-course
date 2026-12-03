-- title: Algebraic simplification: `simplify` and `eval_simplify`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

#guard simplify (add (var "x") (num 0)) == var "x"
#guard simplify (add (num 0) (var "x")) == var "x"
#guard simplify (sub (var "x") (num 0)) == var "x"
#guard simplify (mul (num 1) (var "y")) == var "y"
#guard simplify (mul (var "y") (num 1)) == var "y"
#guard simplify (mul (var "x") (num 0)) == num 0
#guard simplify (mul (num 0) (var "x")) == num 0
#guard simplify (neg (neg (var "x"))) == var "x"
#guard simplify (add (num 2) (num 3)) == num 5
#guard simplify (neg (num 4)) == num (-4)
#guard simplify (sub (num 2) (num 5)) == num (-3)
#guard simplify (mul (num 2) (num 3)) == num 6
-- bottom-up: children are simplified first
#guard simplify (mul (var "x") (add (num 2) (num (-2)))) == num 0
#guard simplify (sub (add (var "x") (num 0)) (mul (num 0) (var "y"))) == var "x"
#guard simplify (add (mul (num 1) (var "x")) (neg (neg (num 0)))) == var "x"
-- nothing else changes
#guard simplify (add (var "x") (var "y")) == add (var "x") (var "y")
#guard simplify (sub (num 0) (var "x")) == sub (num 0) (var "x")
#guard simplify (add (num 1) (add (num 2) (var "x"))) == add (num 1) (add (num 2) (var "x"))
#guard simplify (mul (var "x") (num 2)) == mul (var "x") (num 2)

theorem check_eval_simplify :
    ∀ (env : Env) (e : Expr), eval env (simplify e) = eval env e :=
  @eval_simplify

#print axioms check_eval_simplify
