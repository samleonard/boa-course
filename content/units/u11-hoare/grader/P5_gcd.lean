-- title: GCD
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- The program must be the one in the assignment.
example : gcdProg =
  .while (.binop .ne (.var "a") (.var "b")) (.lit (.bool true))
    (.ite (.binop .gt (.var "a") (.var "b"))
      (.assign "a" (.binop .sub (.var "a") (.var "b")))
      (.assign "b" (.binop .sub (.var "b") (.var "a")))) := rfl

theorem check_gcd : ∀ (x y : Int),
    Hoare (fun σ => σ "a" = .int x ∧ σ "b" = .int y ∧ 0 < x ∧ 0 < y) gcdProg
      (fun σ => σ "a" = .int (Int.gcd x y)) := @gcd_correct

#print axioms check_gcd
