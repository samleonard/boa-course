-- title: Congruence: `equiv_seq`, `equiv_ite` and `equiv_while`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_equiv_seq :
    ∀ (s₁ s₁' s₂ s₂' : Stmt), Equiv s₁ s₁' → Equiv s₂ s₂' → Equiv (.seq s₁ s₂) (.seq s₁' s₂') :=
  @equiv_seq

theorem check_equiv_ite :
    ∀ (c : Expr) (s₁ s₁' s₂ s₂' : Stmt), Equiv s₁ s₁' → Equiv s₂ s₂' →
      Equiv (.ite c s₁ s₂) (.ite c s₁' s₂') :=
  @equiv_ite

theorem check_equiv_while :
    ∀ (c inv : Expr) (s s' : Stmt), Equiv s s' → Equiv (.while c inv s) (.while c inv s') :=
  @equiv_while

#print axioms check_equiv_seq
#print axioms check_equiv_ite
#print axioms check_equiv_while
