-- title: Equations between stores: `update_shadow`, `update_comm` and `update_self`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_update_shadow :
    ∀ (env : Env) (x : String) (v w : Int),
      update (update env x v) x w = update env x w :=
  @update_shadow

theorem check_update_comm :
    ∀ (env : Env) (x y : String) (v w : Int), x ≠ y →
      update (update env x v) y w = update (update env y w) x v :=
  @update_comm

theorem check_update_self :
    ∀ (env : Env) (x : String), update env x (env x) = env :=
  @update_self

#print axioms check_update_shadow
#print axioms check_update_comm
#print axioms check_update_self
