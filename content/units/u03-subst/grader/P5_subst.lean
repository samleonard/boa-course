-- title: The substitution lemma: `subst` and `eval_subst`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

#guard subst "x" (num 3) (var "x") == num 3
#guard subst "x" (num 3) (var "y") == var "y"
#guard subst "x" (num 3) (add (var "x") (var "y")) == add (num 3) (var "y")
#guard subst "x" (var "z") (mul (neg (var "x")) (sub (var "x") (num 1))) ==
  mul (neg (var "z")) (sub (var "z") (num 1))
-- no folding
#guard subst "x" (num 3) (add (var "x") (num 1)) == add (num 3) (num 1)
-- the replacement is inserted as is, and not substituted into again
#guard subst "x" (add (var "x") (num 1)) (mul (var "x") (var "x")) ==
  mul (add (var "x") (num 1)) (add (var "x") (num 1))

theorem check_eval_subst :
    ∀ (env : Env) (x : String) (e' e : Expr),
      eval env (subst x e' e) = eval (update env x (eval env e')) e :=
  @eval_subst

#print axioms check_eval_subst
