-- title: A recursive procedure
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_mul : mulProgram.Correct := mulProgram_correct

-- The program must be the one in the assignment.
example : mulProgram.procs = [("mul", mulProc)] := rfl
example : mulProgram.body = .call "t" "mul" [.lit (.int 6), .lit (.int 7)] := rfl
example : mulProgram.ensures = .binop .eq (.var "t") (.lit (.int 42)) := rfl
example : mulProc.ensures = .binop .eq (.var "r") (.binop .mul (.var "a") (.var "b")) := rfl
example : mulProc.requires = .binop .ge (.var "b") (.lit (.int 0)) := rfl
example : mulProc.body = .ite (.binop .eq (.var "b") (.lit (.int 0)))
    (.assign "r" (.lit (.int 0)))
    (.seq (.call "r" "mul" [.var "a", .binop .sub (.var "b") (.lit (.int 1))])
      (.assign "r" (.binop .add (.var "r") (.var "a")))) := rfl

#print axioms check_mul
