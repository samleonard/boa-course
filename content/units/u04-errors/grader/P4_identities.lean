-- title: Identities that need hypotheses: `not not` and `e * 0`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_not_not_counterexample :
    ∃ (σ : Store) (e : Expr), eval σ (.unop .not (.unop .not e)) ≠ eval σ e :=
  not_not_counterexample

theorem check_eval_not_not :
    ∀ (σ : Store) (e : Expr) (b : Bool), eval σ e = .ok (.bool b) →
      eval σ (.unop .not (.unop .not e)) = eval σ e :=
  @eval_not_not

theorem check_mul_zero_counterexample :
    ∃ (σ : Store) (e : Expr), eval σ (.binop .mul e (.lit (.int 0))) ≠ .ok (.int 0) :=
  mul_zero_counterexample

theorem check_eval_mul_zero :
    ∀ (σ : Store) (e : Expr) (n : Int), eval σ e = .ok (.int n) →
      eval σ (.binop .mul e (.lit (.int 0))) = .ok (.int 0) :=
  @eval_mul_zero

#print axioms check_not_not_counterexample
#print axioms check_eval_not_not
#print axioms check_mul_zero_counterexample
#print axioms check_eval_mul_zero
