-- title: Free variables: `fv` and `eval_agree`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

def e₁ : Expr := .binop .add (.var "x") (.unop .neg (.var "y"))
def e₂ : Expr := .and (.var "b") (.binop .lt (.lit (.int 1)) (.var "z"))

#guard (fv e₁).contains "x" && (fv e₁).contains "y" && !(fv e₁).contains "z"
#guard (fv e₂).contains "b" && (fv e₂).contains "z" && !(fv e₂).contains "x"
#guard fv (.lit (.int 3)) == []
#guard (fv (.or (.var "p") (.var "q"))).contains "q"

theorem check_eval_agree : ∀ (σ₁ σ₂ : Store) (e : Expr), (∀ x ∈ fv e, σ₁ x = σ₂ x) →
    eval σ₁ e = eval σ₂ e := eval_agree

#print axioms check_eval_agree
