-- title: The statement checker: `checkStmt` and `checkStmt_sound`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr Stmt

-- `StmtOk` must be exactly the one in the assignment.
example (Γ : Ctx) : StmtOk Γ .skip := StmtOk.skip
example : ∀ (Γ : Ctx) (x : Ident) (e : Expr) (τ : Ty),
    Γ x = some τ → HasType Γ e τ → StmtOk Γ (.assign x e) := @StmtOk.assign
example : ∀ (Γ : Ctx) (s₁ s₂ : Stmt),
    StmtOk Γ s₁ → StmtOk Γ s₂ → StmtOk Γ (.seq s₁ s₂) := @StmtOk.seq
example : ∀ (Γ : Ctx) (c : Expr) (s₁ s₂ : Stmt),
    HasType Γ c .bool → StmtOk Γ s₁ → StmtOk Γ s₂ → StmtOk Γ (.ite c s₁ s₂) := @StmtOk.ite
example : ∀ (Γ : Ctx) (e : Expr), HasType Γ e .bool → StmtOk Γ (.assert e) := @StmtOk.assert

def n (k : Int) : Expr := lit (.int k)
def Γ : Ctx := fun x => if x = "x" then some .int else if x = "b" then some .bool else none

#guard checkStmt Γ skip
#guard checkStmt Γ (assign "x" (binop .add (var "x") (n 1)))
#guard checkStmt Γ (assign "b" (binop .lt (var "x") (n 1)))
#guard !checkStmt Γ (assign "x" (var "b"))
#guard !checkStmt Γ (assign "b" (n 1))
-- undeclared variables
#guard !checkStmt Γ (assign "y" (n 1))
#guard !checkStmt Γ (assign "x" (var "y"))
#guard checkStmt Γ (seq (assign "x" (n 1)) (assert (binop .eq (var "x") (n 1))))
#guard !checkStmt Γ (seq (assign "x" (n 1)) (assert (var "x")))
#guard !checkStmt Γ (seq (assign "x" (var "b")) skip)
#guard checkStmt Γ (Stmt.ite (var "b") (assign "x" (n 1)) skip)
#guard !checkStmt Γ (Stmt.ite (var "x") skip skip)
#guard !checkStmt Γ (Stmt.ite (var "b") skip (assign "b" (n 0)))
#guard !checkStmt Γ (Stmt.ite (var "b") (assign "x" (lit (.bool true))) skip)
-- division by zero is a run-time error, not a type error
#guard checkStmt Γ (assign "x" (binop .div (n 1) (n 0)))

theorem check_checkStmt_sound :
    ∀ (Γ : Ctx) (s : Stmt), checkStmt Γ s = true → StmtOk Γ s :=
  @checkStmt_sound

#print axioms check_checkStmt_sound
