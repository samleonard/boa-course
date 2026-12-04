-- title: The height check is sound: `exec_of_height`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_exec_of_height :
    ∀ (env : Env) (is : List Instr) (s : List Int) (m : Nat),
      height is s.length = some m → ∃ s', exec env is s = some s' ∧ s'.length = m :=
  @exec_of_height

#print axioms check_exec_of_height
