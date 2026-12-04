-- title: Compiler correctness: `exec_compile_append` and `exec_compile`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_exec_compile_append :
    ∀ (env : Env) (e : Expr) (is : List Instr) (s : List Int),
      exec env (compile e ++ is) s = exec env is (eval env e :: s) :=
  @exec_compile_append

theorem check_exec_compile :
    ∀ (env : Env) (e : Expr), exec env (compile e) [] = some [eval env e] :=
  @exec_compile

#print axioms check_exec_compile_append
#print axioms check_exec_compile
