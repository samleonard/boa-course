-- title: Small-step to big-step: `star_bigStep`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_star_bigStep :
    ∀ {s : Stmt} {σ : Store} {o : Outcome}, Star SmallStep (.run s σ) (.done o) → BigStep s σ o :=
  @star_bigStep

#print axioms check_star_bigStep
