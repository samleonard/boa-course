-- title: Only free variables matter: `eval_agree` and `eval_update_not_fv`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_eval_agree :
    ∀ (env₁ env₂ : Env) (e : Expr), (∀ x ∈ fv e, env₁ x = env₂ x) →
      eval env₁ e = eval env₂ e :=
  @eval_agree

theorem check_eval_update_not_fv :
    ∀ (env : Env) (x : String) (v : Int) (e : Expr), x ∉ fv e →
      eval (update env x v) e = eval env e :=
  @eval_update_not_fv

#print axioms check_eval_agree
#print axioms check_eval_update_not_fv
