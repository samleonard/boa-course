-- title: `Star` and determinism: `Star.single`, `Star.trans` and `smallStep_det`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- `Star` must be exactly the one in the assignment.
example : ∀ {α : Type} (r : α → α → Prop) (a : α), Star r a a := @Star.refl
example : ∀ {α : Type} (r : α → α → Prop) (a b c : α), r a b → Star r b c → Star r a c :=
  @Star.step

theorem check_single : ∀ {α : Type} {r : α → α → Prop} {a b : α}, r a b → Star r a b :=
  @Star.single
theorem check_trans :
    ∀ {α : Type} {r : α → α → Prop} {a b c : α}, Star r a b → Star r b c → Star r a c :=
  @Star.trans
theorem check_det : ∀ {c c₁ c₂ : Config}, SmallStep c c₁ → SmallStep c c₂ → c₁ = c₂ :=
  @smallStep_det

#print axioms check_single
#print axioms check_trans
#print axioms check_det
