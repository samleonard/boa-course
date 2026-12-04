-- title: Running code in pieces: `exec_append`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_exec_append :
    ∀ (env : Env) (is₁ is₂ : List Instr) (s : List Int),
      exec env (is₁ ++ is₂) s = (exec env is₁ s).bind (exec env is₂) :=
  @exec_append

#print axioms check_exec_append
