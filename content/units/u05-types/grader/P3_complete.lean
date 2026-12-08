-- title: Completeness, uniqueness and `Decidable`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

theorem check_typeOf_complete :
    ∀ (Γ : Ctx) (e : Expr) (τ : Ty), HasType Γ e τ → typeOf Γ e = some τ :=
  @typeOf_complete

theorem check_unique :
    ∀ {Γ : Ctx} {e : Expr} {τ₁ τ₂ : Ty}, HasType Γ e τ₁ → HasType Γ e τ₂ → τ₁ = τ₂ :=
  @HasType.unique

def Γ : Ctx := fun x => if x = "x" then some .int else if x = "b" then some .bool else none

theorem check_decide_yes :
    HasType Γ (.and (var "b") (binop .lt (var "x") (lit (.int 3)))) .bool := by decide
theorem check_decide_no :
    ¬ HasType Γ (binop .eq (var "x") (var "b")) .bool := by decide

#print axioms check_typeOf_complete
#print axioms check_unique
#print axioms check_decide_yes
#print axioms check_decide_no
