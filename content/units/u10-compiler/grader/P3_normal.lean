-- title: Statements, normal runs: `compile_normal`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

theorem check_compile_normal :
    ∀ (s : Stmt) (σ σ' : Store), BigStep s σ (.normal σ') →
      Star (MStep (compile s)) ⟨0, [], encStore σ⟩ ⟨(compile s).length, [], encStore σ'⟩ :=
  @compile_normal

#print axioms check_compile_normal
