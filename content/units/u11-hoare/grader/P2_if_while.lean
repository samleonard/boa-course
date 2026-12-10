-- title: `if` and `while`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_if : ∀ (P Q : Assn) (c : Expr) (s₁ s₂ : Stmt),
    (∀ σ, P σ → holds σ c ∨ isFalse σ c) →
    Hoare (fun σ => P σ ∧ holds σ c) s₁ Q → Hoare (fun σ => P σ ∧ isFalse σ c) s₂ Q →
    Hoare P (.ite c s₁ s₂) Q := @hoare_if
theorem check_while : ∀ (I : Assn) (c inv : Expr) (s : Stmt),
    (∀ σ, I σ → holds σ c ∨ isFalse σ c) → Hoare (fun σ => I σ ∧ holds σ c) s I →
    Hoare I (.while c inv s) (fun σ => I σ ∧ isFalse σ c) := @hoare_while

#print axioms check_if
#print axioms check_while
