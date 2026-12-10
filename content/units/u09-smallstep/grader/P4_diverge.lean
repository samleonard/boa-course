-- title: Divergence: `while_true_diverges_small`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_diverges :
    ∀ (inv : Expr) (σ : Store) (c : Config),
      Star SmallStep (.run (.while (.lit (.bool true)) inv .skip) σ) c → ∃ c', SmallStep c c' :=
  @while_true_diverges_small

#print axioms check_diverges
