-- title: Divergence (challenge): `compile_diverges`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

theorem check_compile_diverges :
    ∀ (s : Stmt) (σ : Store), (∀ o, ¬ BigStep s σ o) →
      ∀ n, runFuel (compile s) n ⟨0, [], encStore σ⟩ = .outOfFuel :=
  @compile_diverges

#print axioms check_compile_diverges
