-- title: Progress and preservation: `progress` and `preservation`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- `CfgOk` must be exactly the one in the assignment.
example : ∀ Γ s σ, CfgOk Γ (.run s σ) = (StmtOk Γ s ∧ StoreOk Γ σ) := fun _ _ _ => rfl
example : ∀ Γ σ, CfgOk Γ (.done (.normal σ)) = StoreOk Γ σ := fun _ _ => rfl
example : ∀ Γ err, CfgOk Γ (.done (.error err)) = (err ≠ .typeError) := fun _ _ => rfl

theorem check_progress : ∀ (s : Stmt) (σ : Store), ∃ c, SmallStep (.run s σ) c := @progress
theorem check_preservation :
    ∀ {Γ : Ctx} {c c' : Config}, SmallStep c c' → CfgOk Γ c → CfgOk Γ c' :=
  @preservation

#print axioms check_progress
#print axioms check_preservation
