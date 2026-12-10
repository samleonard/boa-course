-- title: Dead assignments (challenge): `dce` and `dce_correct`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

def assigns : Stmt → Nat
  | .assign _ _ => 1
  | .seq s₁ s₂ | .ite _ s₁ s₂ => assigns s₁ + assigns s₂
  | .while _ _ s => assigns s
  | .skip | .assert _ => 0

def n (k : Int) : Expr := lit (.int k)

#guard assigns (dce (.seq (.assign "x" (n 1)) (.assign "x" (n 2)))) == 1
-- this one fails, so it has to stay
#guard assigns (dce (.seq (.assign "x" (binop .div (n 1) (n 0))) (.assign "x" (n 2)))) == 2

theorem check_dce_correct : ∀ (s : Stmt), Equiv (dce s) s := @dce_correct

#print axioms check_dce_correct
