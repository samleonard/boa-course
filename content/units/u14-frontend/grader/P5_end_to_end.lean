-- title: The end-to-end theorem
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_noCalls : ∀ (s : Stmt), NoCalls s → NoCalls (optimize s) := optimize_noCalls

theorem check_end_to_end : ∀ (src : String) (p : Program) (σ : Store), parse src = .ok p →
    p.check = true → p.VCs → NoCalls p.body → Fits p.decls σ → holds σ p.requires →
    (∃ σ', BigStep p.penv p.body σ (.normal σ') ∧ holds σ' p.ensures ∧
      Star (MStep (compile (optimize p.body)))
        ⟨0, [], encStore σ⟩ ⟨(compile (optimize p.body)).length, [], encStore σ'⟩) ∨
    (∀ o, ¬ BigStep p.penv p.body σ o) := end_to_end

#print axioms check_noCalls
#print axioms check_end_to_end
