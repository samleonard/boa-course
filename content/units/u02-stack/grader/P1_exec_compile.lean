-- title: `Instr`, `exec` and `compile`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

def testEnv : Env := fun x => if x = "x" then 5 else if x = "y" then -2 else 0

-- exec
#guard exec testEnv [] [1, 2] == some [1, 2]
#guard exec testEnv [.push 3, .load "x"] [] == some [5, 3]
#guard exec testEnv [.push 7, .push 2, .sub] [] == some [5]
#guard exec testEnv [.push 7, .push 2, .add] [10] == some [9, 10]
#guard exec testEnv [.push 7, .push 2, .mul] [] == some [14]
#guard exec testEnv [.load "y", .neg] [] == some [2]
#guard exec testEnv [.sub] [2, 7] == some [5]
-- underflow
#guard exec testEnv [.add] [1] == none
#guard exec testEnv [.neg] [] == none
#guard exec testEnv [.push 1, .mul, .push 2] [] == none
-- whatever follows an underflow doesn't matter
#guard exec testEnv [.neg, .push 1] [] == none

-- compile
#guard compile (.num 4) == [.push 4]
#guard compile (.var "x") == [.load "x"]
#guard compile (.neg (.var "x")) == [.load "x", .neg]
#guard compile (.sub (.num 1) (.var "x")) == [.push 1, .load "x", .sub]
#guard compile (.mul (.add (.num 1) (.num 2)) (.neg (.var "y"))) ==
  [.push 1, .push 2, .add, .load "y", .neg, .mul]

-- running compiled code
#guard exec testEnv (compile (.sub (.mul (.num 2) (.add (.var "x") (.num 1))) (.neg (.num 3)))) [] == some [15]
