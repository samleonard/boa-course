-- title: Statements, errors: `compile_error`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

theorem check_compile_error :
    ∀ (s : Stmt) (σ : Store) (err : Error), BigStep s σ (.error err) → err ≠ .typeError →
      ∃ m, Star (MStep (compile s)) ⟨0, [], encStore σ⟩ m ∧ step (compile s) m = .error err :=
  @compile_error

#print axioms check_compile_error
