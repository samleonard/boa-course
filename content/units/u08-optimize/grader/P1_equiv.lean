-- title: An equivalence relation: `Equiv.refl`, `Equiv.symm` and `Equiv.trans`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- `Equiv` must be exactly the one in the assignment.
example : ∀ s₁ s₂, Equiv s₁ s₂ = ∀ σ o, (BigStep s₁ σ o ↔ BigStep s₂ σ o) := fun _ _ => rfl

theorem check_refl : ∀ (s : Stmt), Equiv s s := @Equiv.refl
theorem check_symm : ∀ {s₁ s₂ : Stmt}, Equiv s₁ s₂ → Equiv s₂ s₁ := @Equiv.symm
theorem check_trans : ∀ {s₁ s₂ s₃ : Stmt}, Equiv s₁ s₂ → Equiv s₂ s₃ → Equiv s₁ s₃ :=
  @Equiv.trans

#print axioms check_refl
#print axioms check_symm
#print axioms check_trans
