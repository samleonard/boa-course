-- title: Sum and division
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- The programs must be the ones in the assignment.
example : sumProg =
  .seq (.assign "i" (.lit (.int 0))) (.seq (.assign "s" (.lit (.int 0)))
    (.while (.binop .lt (.var "i") (.var "n")) sumInv
      (.seq (.assign "i" (.binop .add (.var "i") (.lit (.int 1))))
            (.assign "s" (.binop .add (.var "s") (.var "i")))))) := rfl
example : divProg =
  .seq (.assign "q" (.lit (.int 0))) (.seq (.assign "r" (.var "x"))
    (.while (.binop .ge (.var "r") (.var "y")) (.lit (.bool true))
      (.seq (.assign "r" (.binop .sub (.var "r") (.var "y")))
            (.assign "q" (.binop .add (.var "q") (.lit (.int 1))))))) := rfl

theorem check_sum : ∀ (n : Int),
    Hoare (fun σ => σ "n" = .int n ∧ 0 ≤ n) sumProg
      (fun σ => ∃ s, σ "s" = .int s ∧ 2 * s = n * (n + 1)) := @sum_correct
theorem check_div : ∀ (a b : Int),
    Hoare (fun σ => σ "x" = .int a ∧ σ "y" = .int b ∧ 0 ≤ a ∧ 0 < b) divProg
      (fun σ => ∃ q r, σ "q" = .int q ∧ σ "r" = .int r ∧ a = q * b + r ∧ 0 ≤ r ∧ r < b) :=
  @div_correct

#print axioms check_sum
#print axioms check_div
