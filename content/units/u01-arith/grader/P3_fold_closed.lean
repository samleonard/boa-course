-- title: Closed expressions fold to a literal: `closed` and `fold_closed`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

#guard closed (num 1) == true
#guard closed (var "x") == false
#guard closed (add (num 1) (mul (num 2) (neg (num 3)))) == true
#guard closed (add (num 1) (mul (num 2) (neg (var "y")))) == false

theorem check_fold_closed :
    ∀ (env : Env) (e : Expr), closed e = true → fold e = .num (eval env e) :=
  @fold_closed

#print axioms check_fold_closed
