-- title: Updating a store: `update`, `update_same` and `update_other`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

def σ₀ : Store := fun x => if x = "x" then .int 5 else if x = "b" then .bool true else .int 0

#guard update σ₀ "x" (.int 9) "x" == .int 9
#guard update σ₀ "x" (.int 9) "b" == .bool true
#guard update σ₀ "x" (.bool false) "x" == .bool false
#guard update σ₀ "z" (.int 1) "z" == .int 1
#guard update σ₀ "z" (.int 1) "q" == .int 0
#guard update (update σ₀ "x" (.int 1)) "x" (.int 2) "x" == .int 2
#guard update (update σ₀ "x" (.int 1)) "b" (.int 2) "x" == .int 1

theorem check_update_same :
    ∀ (σ : Store) (x : Ident) (v : Val), update σ x v x = v :=
  @update_same

theorem check_update_other :
    ∀ (σ : Store) (x y : Ident) (v : Val), y ≠ x → update σ x v y = σ y :=
  @update_other

#print axioms check_update_same
#print axioms check_update_other
