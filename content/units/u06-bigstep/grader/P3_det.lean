-- title: Determinism: `bigStep_det`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_bigStep_det :
    ∀ {s : Stmt} {σ : Store} {o₁ o₂ : Outcome}, BigStep s σ o₁ → BigStep s σ o₂ → o₁ = o₂ :=
  @bigStep_det

#print axioms check_bigStep_det
