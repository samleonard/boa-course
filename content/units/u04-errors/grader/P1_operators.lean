-- title: Values and operators: `evalUnOp` and `evalBinOp`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- Except has no built-in ==, so the tests compare results with this.
def same : Except Error Val → Except Error Val → Bool
  | .ok a, .ok b => a == b
  | .error a, .error b => a == b
  | _, _ => false

def okInt (n : Int) : Except Error Val := .ok (.int n)
def okBool (b : Bool) : Except Error Val := .ok (.bool b)
def err (e : Error) : Except Error Val := .error e

-- arithmetic
#guard same (evalBinOp .add (.int 2) (.int 3)) (okInt 5)
#guard same (evalBinOp .sub (.int 2) (.int 3)) (okInt (-1))
#guard same (evalBinOp .mul (.int (-2)) (.int 3)) (okInt (-6))
#guard same (evalUnOp .neg (.int 4)) (okInt (-4))
-- floor division and modulo, as in Python
#guard same (evalBinOp .div (.int 7) (.int 2)) (okInt 3)
#guard same (evalBinOp .div (.int (-7)) (.int 2)) (okInt (-4))
#guard same (evalBinOp .div (.int 7) (.int (-2))) (okInt (-4))
#guard same (evalBinOp .div (.int (-7)) (.int (-2))) (okInt 3)
#guard same (evalBinOp .mod (.int 7) (.int 2)) (okInt 1)
#guard same (evalBinOp .mod (.int (-7)) (.int 2)) (okInt 1)
#guard same (evalBinOp .mod (.int 7) (.int (-2))) (okInt (-1))
#guard same (evalBinOp .mod (.int (-7)) (.int (-2))) (okInt (-1))
#guard same (evalBinOp .div (.int 7) (.int 0)) (err .divByZero)
#guard same (evalBinOp .mod (.int 7) (.int 0)) (err .divByZero)
#guard same (evalBinOp .div (.int 0) (.int 0)) (err .divByZero)
-- comparisons
#guard same (evalBinOp .eq (.int 2) (.int 2)) (okBool true)
#guard same (evalBinOp .eq (.bool true) (.bool false)) (okBool false)
#guard same (evalBinOp .ne (.int 2) (.int 3)) (okBool true)
#guard same (evalBinOp .ne (.bool true) (.bool true)) (okBool false)
#guard same (evalBinOp .lt (.int 2) (.int 3)) (okBool true)
#guard same (evalBinOp .le (.int 3) (.int 3)) (okBool true)
#guard same (evalBinOp .gt (.int 2) (.int 3)) (okBool false)
#guard same (evalBinOp .ge (.int 2) (.int 3)) (okBool false)
#guard same (evalUnOp .not (.bool true)) (okBool false)
-- type errors
#guard same (evalBinOp .add (.bool true) (.int 1)) (err .typeError)
#guard same (evalBinOp .eq (.int 1) (.bool true)) (err .typeError)
#guard same (evalBinOp .lt (.bool false) (.bool true)) (err .typeError)
#guard same (evalBinOp .div (.bool true) (.int 0)) (err .typeError)
#guard same (evalUnOp .neg (.bool true)) (err .typeError)
#guard same (evalUnOp .not (.int 0)) (err .typeError)
