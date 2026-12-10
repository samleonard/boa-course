-- title: Loop unrolling: `equiv_unroll`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

theorem check_equiv_unroll :
    ∀ (c inv : Expr) (s : Stmt), Equiv (.while c inv s) (.ite c (.seq s (.while c inv s)) .skip) :=
  @equiv_unroll

#print axioms check_equiv_unroll
