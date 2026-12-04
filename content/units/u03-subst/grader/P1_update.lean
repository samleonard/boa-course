-- title: Updating a store: `update`, `update_same` and `update_other`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

def testEnv : Env := fun x => if x = "x" then 5 else if x = "y" then -2 else 0

#guard update testEnv "x" 9 "x" == 9
#guard update testEnv "x" 9 "y" == -2
#guard update testEnv "x" 9 "zzz" == 0
#guard update testEnv "z" 1 "z" == 1
#guard update (update testEnv "x" 1) "x" 2 "x" == 2
#guard update (update testEnv "x" 1) "y" 2 "x" == 1

theorem check_update_same :
    ∀ (env : Env) (x : String) (v : Int), update env x v x = v :=
  @update_same

theorem check_update_other :
    ∀ (env : Env) (x y : String) (v : Int), y ≠ x → update env x v y = env y :=
  @update_other

#print axioms check_update_same
#print axioms check_update_other
