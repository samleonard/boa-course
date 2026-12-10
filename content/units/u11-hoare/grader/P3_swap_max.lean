-- title: Swap and max
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- The programs must be the ones in the assignment.
example : swapProg =
    .seq (.assign "t" (.var "x")) (.seq (.assign "x" (.var "y")) (.assign "y" (.var "t"))) := rfl
example : maxProg =
    .ite (.binop .lt (.var "x") (.var "y")) (.assign "m" (.var "y")) (.assign "m" (.var "x")) := rfl

theorem check_swap : ∀ (a b : Val),
    Hoare (fun σ => σ "x" = a ∧ σ "y" = b) swapProg (fun σ => σ "x" = b ∧ σ "y" = a) :=
  @swap_correct
theorem check_max : ∀ (a b : Int),
    Hoare (fun σ => σ "x" = .int a ∧ σ "y" = .int b) maxProg (fun σ => σ "m" = .int (max a b)) :=
  @max_correct

#print axioms check_swap
#print axioms check_max
