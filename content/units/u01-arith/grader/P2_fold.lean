-- title: Constant folding: `fold` and `eval_fold`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

#guard fold (add (num 1) (num 2)) == num 3
#guard fold (neg (num 4)) == num (-4)
#guard fold (var "x") == var "x"
#guard fold (add (var "x") (mul (num 2) (num 3))) == add (var "x") (num 6)
#guard fold (sub (mul (num 2) (num 3)) (add (num 1) (num 1))) == num 4
#guard fold (neg (add (var "x") (num 0))) == neg (add (var "x") (num 0))
-- folding only combines literals; it does not reassociate
#guard fold (add (add (var "x") (num 1)) (num 2)) == add (add (var "x") (num 1)) (num 2)

theorem check_eval_fold :
    ∀ (env : Env) (e : Expr), eval env (fold e) = eval env e :=
  @eval_fold

#print axioms check_eval_fold
