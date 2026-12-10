-- title: Adequacy: `execFuel_adequate`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_execFuel_adequate :
    ∀ (s : Stmt) (σ : Store) (o : Outcome), BigStep s σ o → ∃ n, execFuel n s σ = some o :=
  @execFuel_adequate

#print axioms check_execFuel_adequate
