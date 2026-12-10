-- title: Verified programs
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_sum : sumProgram.Correct := sumProgram_correct
theorem check_swap : swapProgram.Correct := swapProgram_correct
theorem check_max : maxProgram.Correct := maxProgram_correct
theorem check_div : divProgram.Correct := divProgram_correct

-- The programs must be the ones in the assignment.
example : sumProgram.decls = [("n", .int), ("i", .int), ("s", .int)] := rfl
example : sumProgram.body = sumProg := rfl
example : swapProgram.body = swapProg := rfl
example : maxProgram.body = maxProg := rfl
example : swapProgram.ensures =
    .and (.binop .eq (.var "x") (.var "y0")) (.binop .eq (.var "y") (.var "x0")) := rfl
example : divProgram.ensures =
    .and (.binop .eq (.var "x") (.binop .add (.binop .mul (.var "q") (.var "y")) (.var "r")))
      (.and (.binop .le (.lit (.int 0)) (.var "r")) (.binop .lt (.var "r") (.var "y"))) := rfl

#print axioms check_sum
#print axioms check_swap
#print axioms check_max
#print axioms check_div
