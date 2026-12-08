-- title: `simplify` preserves types: `simplify_typed`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_simplify_typed :
    ∀ (Γ : Ctx) (e : Expr) (τ : Ty), HasType Γ e τ → HasType Γ (simplify e) τ :=
  @simplify_typed

#print axioms check_simplify_typed
