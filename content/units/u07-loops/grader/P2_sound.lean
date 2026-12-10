-- title: Soundness: `execFuel_sound`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- `BigStep` must be exactly the one in the assignment.
example : ∀ σ, BigStep .skip σ (.normal σ) := @BigStep.skip
example : ∀ x e σ v, eval σ e = .ok v → BigStep (.assign x e) σ (.normal (update σ x v)) :=
  @BigStep.assign_ok
example : ∀ x e σ err, eval σ e = .error err → BigStep (.assign x e) σ (.error err) :=
  @BigStep.assign_err
example : ∀ s₁ s₂ σ σ' o,
    BigStep s₁ σ (.normal σ') → BigStep s₂ σ' o → BigStep (.seq s₁ s₂) σ o :=
  @BigStep.seq_normal
example : ∀ s₁ s₂ σ err, BigStep s₁ σ (.error err) → BigStep (.seq s₁ s₂) σ (.error err) :=
  @BigStep.seq_err
example : ∀ c s₁ s₂ σ o,
    eval σ c = .ok (.bool true) → BigStep s₁ σ o → BigStep (.ite c s₁ s₂) σ o :=
  @BigStep.ite_true
example : ∀ c s₁ s₂ σ o,
    eval σ c = .ok (.bool false) → BigStep s₂ σ o → BigStep (.ite c s₁ s₂) σ o :=
  @BigStep.ite_false
example : ∀ c s₁ s₂ σ err, eval σ c = .error err → BigStep (.ite c s₁ s₂) σ (.error err) :=
  @BigStep.ite_err
example : ∀ c s₁ s₂ σ n,
    eval σ c = .ok (.int n) → BigStep (.ite c s₁ s₂) σ (.error .typeError) :=
  @BigStep.ite_int
example : ∀ e σ, eval σ e = .ok (.bool true) → BigStep (.assert e) σ (.normal σ) :=
  @BigStep.assert_true
example : ∀ e σ, eval σ e = .ok (.bool false) → BigStep (.assert e) σ (.error .assertFail) :=
  @BigStep.assert_false
example : ∀ e σ err, eval σ e = .error err → BigStep (.assert e) σ (.error err) :=
  @BigStep.assert_err
example : ∀ e σ n, eval σ e = .ok (.int n) → BigStep (.assert e) σ (.error .typeError) :=
  @BigStep.assert_int
example : ∀ c inv s σ, eval σ c = .ok (.bool false) → BigStep (.while c inv s) σ (.normal σ) :=
  @BigStep.while_false
example : ∀ c inv s σ σ' o, eval σ c = .ok (.bool true) → BigStep s σ (.normal σ') →
    BigStep (.while c inv s) σ' o → BigStep (.while c inv s) σ o :=
  @BigStep.while_true
example : ∀ c inv s σ err, eval σ c = .ok (.bool true) → BigStep s σ (.error err) →
    BigStep (.while c inv s) σ (.error err) :=
  @BigStep.while_body_err
example : ∀ c inv s σ err, eval σ c = .error err → BigStep (.while c inv s) σ (.error err) :=
  @BigStep.while_err
example : ∀ c inv s σ n,
    eval σ c = .ok (.int n) → BigStep (.while c inv s) σ (.error .typeError) :=
  @BigStep.while_int

theorem check_execFuel_sound :
    ∀ (n : Nat) (s : Stmt) (σ : Store) (o : Outcome), execFuel n s σ = some o → BigStep s σ o :=
  @execFuel_sound

#print axioms check_execFuel_sound
