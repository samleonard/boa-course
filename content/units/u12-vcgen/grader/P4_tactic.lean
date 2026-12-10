-- title: The `boa_vc` tactic
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- abs: y := x, negated if it's negative
def absProgram : Program where
  name := "abs"
  decls := [("x", .int), ("y", .int)]
  requires := .lit (.bool true)
  ensures := .and (.binop .ge (.var "y") (.lit (.int 0)))
    (.or (.binop .eq (.var "y") (.var "x")) (.binop .eq (.var "y") (.unop .neg (.var "x"))))
  body := .ite (.binop .lt (.var "x") (.lit (.int 0)))
    (.assign "y" (.unop .neg (.var "x"))) (.assign "y" (.var "x"))

theorem abs_ok : absProgram.Correct := vcgen_sound _ (by decide) (by boa_vc absProgram)

-- count down to zero, with a flag and an assert
def countProgram : Program where
  name := "count"
  decls := [("n", .int), ("i", .int), ("done", .bool)]
  requires := .binop .ge (.var "n") (.lit (.int 0))
  ensures := .and (.binop .eq (.var "i") (.lit (.int 0))) (.var "done")
  body := .seq (.assign "i" (.var "n")) (.seq (.assign "done" (.lit (.bool false)))
    (.seq (.while (.binop .gt (.var "i") (.lit (.int 0)))
        (.and (.binop .ge (.var "i") (.lit (.int 0))) (.unop .not (.var "done")))
        (.assign "i" (.binop .sub (.var "i") (.lit (.int 1)))))
      (.seq (.assert (.unop .not (.var "done"))) (.assign "done" (.lit (.bool true))))))

theorem count_ok : countProgram.Correct := vcgen_sound _ (by decide) (by boa_vc countProgram)

-- 3 * x by repeated addition; the invariant multiplies two variables
def tripleProgram : Program where
  name := "triple"
  decls := [("x", .int), ("k", .int), ("r", .int)]
  requires := .binop .ge (.var "x") (.lit (.int 0))
  ensures := .binop .eq (.var "r") (.binop .mul (.lit (.int 3)) (.var "x"))
  body := .seq (.assign "k" (.lit (.int 0))) (.seq (.assign "r" (.lit (.int 0)))
    (.while (.binop .lt (.var "k") (.var "x"))
      (.and (.binop .le (.var "k") (.var "x"))
        (.binop .eq (.var "r") (.binop .mul (.lit (.int 3)) (.var "k"))))
      (.seq (.assign "k" (.binop .add (.var "k") (.lit (.int 1))))
            (.assign "r" (.binop .add (.var "r") (.lit (.int 3)))))))

theorem triple_ok : tripleProgram.Correct := vcgen_sound _ (by decide) (by boa_vc tripleProgram)

#print axioms abs_ok
#print axioms count_ok
#print axioms triple_ok
