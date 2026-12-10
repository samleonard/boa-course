-- title: Well-formed programs: `Program.check`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

def mk (decls : List (Ident × Ty)) (req ens : Expr) (body : Stmt) : Program :=
  { name := "t", decls, requires := req, ensures := ens, body }

def tt : Expr := .lit (.bool true)
def ds : List (Ident × Ty) := [("x", .int), ("b", .bool)]

#guard (mk ds tt tt (.assign "x" (.lit (.int 1)))).check
#guard (mk ds (.var "b") (.binop .lt (.var "x") (.lit (.int 3))) .skip).check
-- names must be distinct
#guard !(mk [("x", .int), ("x", .bool)] tt tt .skip).check
-- requires and ensures must be bools
#guard !(mk ds (.var "x") tt .skip).check
#guard !(mk ds tt (.binop .add (.var "x") (.lit (.int 1))) .skip).check
-- the body must type-check
#guard !(mk ds tt tt (.assign "x" (.var "b"))).check
#guard !(mk ds tt tt (.assign "y" (.lit (.int 1)))).check
-- undeclared names are type errors everywhere
#guard !(mk ds (.binop .lt (.var "z") (.lit (.int 0))) tt .skip).check
