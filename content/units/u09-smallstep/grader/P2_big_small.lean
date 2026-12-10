-- title: Big-step to small-step: `bigStep_star`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- `SmallStep` must be exactly the one in the assignment.
example : ∀ σ, SmallStep (.run .skip σ) (.done (.normal σ)) := @SmallStep.skip
example : ∀ x e σ v, eval σ e = .ok v →
    SmallStep (.run (.assign x e) σ) (.done (.normal (update σ x v))) := @SmallStep.assign_ok
example : ∀ x e σ err, eval σ e = .error err →
    SmallStep (.run (.assign x e) σ) (.done (.error err)) := @SmallStep.assign_err
example : ∀ s₁ s₁' s₂ σ σ', SmallStep (.run s₁ σ) (.run s₁' σ') →
    SmallStep (.run (.seq s₁ s₂) σ) (.run (.seq s₁' s₂) σ') := @SmallStep.seq_step
example : ∀ s₁ s₂ σ σ', SmallStep (.run s₁ σ) (.done (.normal σ')) →
    SmallStep (.run (.seq s₁ s₂) σ) (.run s₂ σ') := @SmallStep.seq_normal
example : ∀ s₁ s₂ σ err, SmallStep (.run s₁ σ) (.done (.error err)) →
    SmallStep (.run (.seq s₁ s₂) σ) (.done (.error err)) := @SmallStep.seq_err
example : ∀ c s₁ s₂ σ, eval σ c = .ok (.bool true) →
    SmallStep (.run (.ite c s₁ s₂) σ) (.run s₁ σ) := @SmallStep.ite_true
example : ∀ c s₁ s₂ σ, eval σ c = .ok (.bool false) →
    SmallStep (.run (.ite c s₁ s₂) σ) (.run s₂ σ) := @SmallStep.ite_false
example : ∀ c s₁ s₂ σ err, eval σ c = .error err →
    SmallStep (.run (.ite c s₁ s₂) σ) (.done (.error err)) := @SmallStep.ite_err
example : ∀ c s₁ s₂ σ n, eval σ c = .ok (.int n) →
    SmallStep (.run (.ite c s₁ s₂) σ) (.done (.error .typeError)) := @SmallStep.ite_int
example : ∀ e σ, eval σ e = .ok (.bool true) →
    SmallStep (.run (.assert e) σ) (.done (.normal σ)) := @SmallStep.assert_true
example : ∀ e σ, eval σ e = .ok (.bool false) →
    SmallStep (.run (.assert e) σ) (.done (.error .assertFail)) := @SmallStep.assert_false
example : ∀ e σ err, eval σ e = .error err →
    SmallStep (.run (.assert e) σ) (.done (.error err)) := @SmallStep.assert_err
example : ∀ e σ n, eval σ e = .ok (.int n) →
    SmallStep (.run (.assert e) σ) (.done (.error .typeError)) := @SmallStep.assert_int
example : ∀ c inv s σ, SmallStep (.run (.while c inv s) σ)
    (.run (.ite c (.seq s (.while c inv s)) .skip) σ) := @SmallStep.while

theorem check_bigStep_star :
    ∀ {s : Stmt} {σ : Store} {o : Outcome}, BigStep s σ o → Star SmallStep (.run s σ) (.done o) :=
  @bigStep_star

#print axioms check_bigStep_star
