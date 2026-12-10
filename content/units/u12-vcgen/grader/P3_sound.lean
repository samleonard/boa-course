-- title: Soundness: `vcgen_sound`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- The definitions must be exactly the ones in the assignment.
example : ∀ p : Program, p.Correct = ∀ σ, Fits p.decls σ → holds σ p.requires →
    ∀ o, BigStep p.body σ o → ∃ σ', o = .normal σ' ∧ holds σ' p.ensures := fun _ => rfl
example : ∀ p : Program, p.VCs = (vc p.decls p.body (holds · p.ensures) ∧
    fitsAll p.decls (fun σ => holds σ p.requires → wp p.body (holds · p.ensures) σ)) :=
  fun _ => rfl
example : ∀ c inv s Q, wp (.while c inv s) Q = fun σ => holds σ inv := fun _ _ _ _ => rfl
example : ∀ ds c inv s Q, vc ds (.while c inv s) Q = (vc ds s (holds · inv) ∧
    fitsAll ds (fun σ => holds σ inv →
      (holds σ c ∨ isFalse σ c) ∧ (holds σ c → wp s (holds · inv) σ) ∧ (isFalse σ c → Q σ))) :=
  fun _ _ _ _ _ => rfl
example : ∀ x e Q, wp (.assign x e) Q = fun σ => ∃ v, eval σ e = .ok v ∧ Q (update σ x v) :=
  fun _ _ _ => rfl

theorem check_vcgen_sound : ∀ (p : Program), p.check = true → p.VCs → p.Correct := @vcgen_sound

#print axioms check_vcgen_sound
