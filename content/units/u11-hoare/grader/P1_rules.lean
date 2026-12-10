-- title: The straight-line rules
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- `Hoare` and `holds` must be exactly the ones in the assignment.
example : ∀ P s Q, Hoare P s Q = ∀ σ o, P σ → BigStep s σ o → ∃ σ', o = .normal σ' ∧ Q σ' :=
  fun _ _ _ => rfl
example : ∀ σ e, holds σ e = (eval σ e = .ok (.bool true)) := fun _ _ => rfl
example : ∀ σ e, isFalse σ e = (eval σ e = .ok (.bool false)) := fun _ _ => rfl

theorem check_skip : ∀ (Q : Assn), Hoare Q .skip Q := @hoare_skip
theorem check_assign : ∀ (x : Ident) (e : Expr) (Q : Assn),
    Hoare (fun σ => ∃ v, eval σ e = .ok v ∧ Q (update σ x v)) (.assign x e) Q := @hoare_assign
theorem check_seq : ∀ (A B C : Assn) (s₁ s₂ : Stmt),
    Hoare A s₁ B → Hoare B s₂ C → Hoare A (.seq s₁ s₂) C := @hoare_seq
theorem check_assert : ∀ (Q : Assn) (e : Expr), Hoare (fun σ => holds σ e ∧ Q σ) (.assert e) Q :=
  @hoare_assert
theorem check_consequence : ∀ (A A' B B' : Assn) (s : Stmt),
    Hoare A s B → (∀ σ, A' σ → A σ) → (∀ σ, B σ → B' σ) → Hoare A' s B' := @hoare_consequence

#print axioms check_skip
#print axioms check_assign
#print axioms check_seq
#print axioms check_assert
#print axioms check_consequence
