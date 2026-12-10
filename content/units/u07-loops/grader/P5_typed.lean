-- title: Types and loops: `checkStmt`, `checkStmt_sound` and `bigStep_typed`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

-- `StmtOk` must be exactly the one in the assignment.
example : ∀ Γ, StmtOk Γ .skip := @StmtOk.skip
example : ∀ Γ x e τ, Γ x = some τ → HasType Γ e τ → StmtOk Γ (.assign x e) := @StmtOk.assign
example : ∀ Γ s₁ s₂, StmtOk Γ s₁ → StmtOk Γ s₂ → StmtOk Γ (.seq s₁ s₂) := @StmtOk.seq
example : ∀ Γ c s₁ s₂, HasType Γ c .bool → StmtOk Γ s₁ → StmtOk Γ s₂ →
    StmtOk Γ (.ite c s₁ s₂) := @StmtOk.ite
example : ∀ Γ e, HasType Γ e .bool → StmtOk Γ (.assert e) := @StmtOk.assert
example : ∀ Γ c inv s, HasType Γ c .bool → HasType Γ inv .bool → StmtOk Γ s →
    StmtOk Γ (.while c inv s) := @StmtOk.while

def Γ₀ : Ctx := fun x => if x = "i" then some .int else if x = "b" then some .bool else none
def n (k : Int) : Expr := lit (.int k)
def tt : Expr := lit (.bool true)

#guard checkStmt Γ₀ (.while (binop .lt (var "i") (n 10)) tt (.assign "i" (binop .add (var "i") (n 1))))
#guard checkStmt Γ₀ (.while (var "b") (binop .le (n 0) (var "i")) (.assign "b" (lit (.bool false))))
-- the condition must be a bool
#guard !checkStmt Γ₀ (.while (var "i") tt .skip)
-- so must the invariant
#guard !checkStmt Γ₀ (.while (var "b") (var "i") .skip)
-- and the body must be well-typed
#guard !checkStmt Γ₀ (.while (var "b") tt (.assign "i" (var "b")))
#guard !checkStmt Γ₀ (.seq .skip (.while (var "b") tt (.assign "z" (n 1))))

theorem check_checkStmt_sound :
    ∀ (Γ : Ctx) (s : Stmt), checkStmt Γ s = true → StmtOk Γ s :=
  @checkStmt_sound

theorem check_bigStep_typed :
    ∀ (Γ : Ctx) (s : Stmt) (σ : Store) (o : Outcome), StmtOk Γ s → StoreOk Γ σ →
      BigStep s σ o → o ≠ .error .typeError ∧ ∀ σ', o = .normal σ' → StoreOk Γ σ' :=
  @bigStep_typed

#print axioms check_checkStmt_sound
#print axioms check_bigStep_typed
