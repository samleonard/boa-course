-- title: Stack heights: `height` and `height_compile`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

#guard height [] 3 == some 3
#guard height [.push 1, .load "x", .add] 0 == some 1
#guard height [.push 1, .neg, .neg] 0 == some 1
#guard height [.mul] 2 == some 1
#guard height [.mul] 5 == some 4
#guard height [.mul] 1 == none
#guard height [.neg] 0 == none
#guard height [.push 1, .sub, .push 2] 0 == none
#guard height (compile (.mul (.add (.num 1) (.num 2)) (.neg (.var "y")))) 0 == some 1

theorem check_height_compile :
    ∀ (e : Expr) (n : Nat), height (compile e) n = some (n + 1) :=
  @height_compile

#print axioms check_height_compile
