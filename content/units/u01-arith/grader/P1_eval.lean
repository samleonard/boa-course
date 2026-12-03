-- title: `Expr`, `Env` and `eval`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

def testEnv : Env := fun x => if x = "x" then 5 else if x = "y" then -2 else 0

#guard eval testEnv (num 7) == 7
#guard eval testEnv (var "x") == 5
#guard eval testEnv (var "zzz") == 0
#guard eval testEnv (neg (var "y")) == 2
#guard eval testEnv (add (num 1) (var "x")) == 6
#guard eval testEnv (sub (num 1) (var "x")) == -4
#guard eval testEnv (mul (var "x") (var "y")) == -10
#guard eval testEnv (sub (mul (num 2) (add (var "x") (num 1))) (neg (num 3))) == 15
