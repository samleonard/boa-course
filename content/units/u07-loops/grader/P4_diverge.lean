-- title: Divergence and determinism: `while_true_diverges` and `bigStep_det`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_while_true_diverges :
    ∀ (inv : Expr) (σ : Store) (o : Outcome),
      ¬ BigStep (.while (.lit (.bool true)) inv .skip) σ o :=
  @while_true_diverges

theorem check_bigStep_det :
    ∀ {s : Stmt} {σ : Store} {o₁ o₂ : Outcome}, BigStep s σ o₁ → BigStep s σ o₂ → o₁ = o₂ :=
  @bigStep_det

#print axioms check_while_true_diverges
#print axioms check_bigStep_det
