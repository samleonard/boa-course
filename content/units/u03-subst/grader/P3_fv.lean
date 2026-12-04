-- title: Free variables: `fv` and `closed_iff_fv`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

#guard fv (num 3) == []
#guard fv (var "x") == ["x"]
#guard fv (neg (add (num 1) (num 2))) == []
#guard (fv (add (var "x") (mul (num 2) (var "y")))).contains "x"
#guard (fv (add (var "x") (mul (num 2) (var "y")))).contains "y"
#guard !(fv (add (var "x") (mul (num 2) (var "y")))).contains "z"
#guard (fv (sub (num 1) (neg (var "q")))).contains "q"

theorem check_closed_iff_fv :
    ∀ (e : Expr), closed e = true ↔ fv e = [] :=
  @closed_iff_fv

#print axioms check_closed_iff_fv
