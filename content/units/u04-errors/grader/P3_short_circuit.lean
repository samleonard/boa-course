-- title: Short-circuiting: `eval_and_false` and `eval_or_true`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_eval_and_false :
    ∀ (σ : Store) (e : Expr), eval σ (.and (.lit (.bool false)) e) = .ok (.bool false) :=
  @eval_and_false

theorem check_eval_or_true :
    ∀ (σ : Store) (e : Expr), eval σ (.or (.lit (.bool true)) e) = .ok (.bool true) :=
  @eval_or_true

#print axioms check_eval_and_false
#print axioms check_eval_or_true
