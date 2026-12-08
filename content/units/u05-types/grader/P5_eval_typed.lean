-- title: Type soundness: `eval_typed`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_storeOk :
    ∀ (Γ : Ctx) (σ : Store), StoreOk Γ σ = ∀ x τ, Γ x = some τ → Val.ty (σ x) = τ :=
  fun _ _ => rfl

theorem check_eval_typed :
    ∀ (Γ : Ctx) (σ : Store) (e : Expr) (τ : Ty), HasType Γ e τ → StoreOk Γ σ →
      eval σ e ≠ .error .typeError ∧ ∀ v, eval σ e = .ok v → Val.ty v = τ :=
  @eval_typed

#print axioms check_eval_typed
