-- title: Constant folding that preserves errors: `fold` and `eval_fold`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

def n (k : Int) : Expr := lit (.int k)
def t : Expr := lit (.bool true)
def f : Expr := lit (.bool false)

#guard fold (binop .add (n 1) (binop .mul (n 2) (n 3))) == n 7
#guard fold (binop .add (var "x") (binop .mul (n 2) (n 3))) == binop .add (var "x") (n 6)
#guard fold (unop .neg (n 4)) == n (-4)
#guard fold (binop .lt (n 1) (n 2)) == t
#guard fold (unop .not (binop .eq (n 1) (n 2))) == t
#guard fold (binop .div (n (-7)) (n 2)) == n (-4)
-- operations that fail are left alone
#guard fold (binop .div (n 1) (n 0)) == binop .div (n 1) (n 0)
#guard fold (binop .add (n 1) (binop .div (n 1) (n 0))) == binop .add (n 1) (binop .div (n 1) (n 0))
#guard fold (binop .mul (binop .div (n 1) (n 0)) (n 0)) == binop .mul (binop .div (n 1) (n 0)) (n 0)
#guard fold (binop .add t (n 1)) == binop .add t (n 1)
#guard fold (unop .neg t) == unop .neg t
-- short-circuiting
#guard fold (.and f (var "x")) == f
#guard fold (.and (binop .lt (n 2) (n 1)) (binop .div (n 1) (n 0))) == f
#guard fold (.or t (var "x")) == t
#guard fold (.or (unop .not f) (var "x")) == t
-- but not the other way round: true and e is not e
#guard fold (.and t (var "x")) == .and t (var "x")
#guard fold (.or f (var "x")) == .or f (var "x")
-- folding still happens inside and/or
#guard fold (.and (var "b") (binop .lt (n 1) (n 2))) == .and (var "b") t

theorem check_eval_fold :
    ∀ (σ : Store) (e : Expr), eval σ (fold e) = eval σ e :=
  @eval_fold

#print axioms check_eval_fold
