-- title: The checker is sound: `typeOf_sound`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- `HasType` must be exactly the one in the assignment.
example (Γ : Ctx) (v : Val) : HasType Γ (.lit v) (Val.ty v) := HasType.lit v
example (Γ : Ctx) (x : Ident) (τ : Ty) (h : Γ x = some τ) : HasType Γ (.var x) τ :=
  HasType.var x τ h
example (Γ : Ctx) (op : UnOp) (e : Expr) (τ τ' : Ty) (h : HasType Γ e τ)
    (hop : UnOp.ty op τ = some τ') : HasType Γ (.unop op e) τ' :=
  HasType.unop op e τ τ' h hop
example (Γ : Ctx) (op : BinOp) (e₁ e₂ : Expr) (τ₁ τ₂ τ : Ty) (h₁ : HasType Γ e₁ τ₁)
    (h₂ : HasType Γ e₂ τ₂) (hop : BinOp.ty op τ₁ τ₂ = some τ) :
    HasType Γ (.binop op e₁ e₂) τ :=
  HasType.binop op e₁ e₂ τ₁ τ₂ τ h₁ h₂ hop
example (Γ : Ctx) (e₁ e₂ : Expr) (h₁ : HasType Γ e₁ .bool) (h₂ : HasType Γ e₂ .bool) :
    HasType Γ (.and e₁ e₂) .bool := HasType.and e₁ e₂ h₁ h₂
example (Γ : Ctx) (e₁ e₂ : Expr) (h₁ : HasType Γ e₁ .bool) (h₂ : HasType Γ e₂ .bool) :
    HasType Γ (.or e₁ e₂) .bool := HasType.or e₁ e₂ h₁ h₂

theorem check_typeOf_sound :
    ∀ (Γ : Ctx) (e : Expr) (τ : Ty), typeOf Γ e = some τ → HasType Γ e τ :=
  @typeOf_sound

#print axioms check_typeOf_sound
