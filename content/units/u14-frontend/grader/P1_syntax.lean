-- title: Embedded syntax
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- precedence and associativity (LANGUAGE.md §3)
example : [boa_expr| not a == b and c or d] =
    .or (.and (.unop .not (.binop .eq (.var "a") (.var "b"))) (.var "c")) (.var "d") := rfl
example : [boa_expr| 1 - 2 - 3] =
    .binop .sub (.binop .sub (.lit (.int 1)) (.lit (.int 2))) (.lit (.int 3)) := rfl
example : [boa_expr| a + b * c % d] =
    .binop .add (.var "a") (.binop .mod (.binop .mul (.var "b") (.var "c")) (.var "d")) := rfl
example : [boa_expr| - - x * y] =
    .binop .mul (.unop .neg (.unop .neg (.var "x"))) (.var "y") := rfl
example : [boa_expr| a or b or c and true] =
    .or (.or (.var "a") (.var "b")) (.and (.var "c") (.lit (.bool true))) := rfl
example : [boa_expr| (a or b) and false != c] =
    .and (.or (.var "a") (.var "b")) (.binop .ne (.lit (.bool false)) (.var "c")) := rfl
example : [boa_expr| x / (y - 1) >= 0] =
    .binop .ge (.binop .div (.var "x") (.binop .sub (.var "y") (.lit (.int 1)))) (.lit (.int 0)) :=
  rfl

-- statements and blocks
example : [boa_stmt| if x < 0 { skip } else if x > 0 { x := 1 } else { x := 2; skip; }] =
    .ite (.binop .lt (.var "x") (.lit (.int 0))) .skip
      (.ite (.binop .gt (.var "x") (.lit (.int 0))) (.assign "x" (.lit (.int 1)))
        (.seq (.assign "x" (.lit (.int 2))) .skip)) := rfl
example : [boa_stmt| if b { }] = .ite (.var "b") .skip .skip := rfl
example : [boa_stmt| while i < 3 invariant i >= 0 invariant i <= 3 invariant true { i := i + 1 }] =
    .while (.binop .lt (.var "i") (.lit (.int 3)))
      (.and (.and (.binop .ge (.var "i") (.lit (.int 0))) (.binop .le (.var "i") (.lit (.int 3))))
        (.lit (.bool true)))
      (.assign "i" (.binop .add (.var "i") (.lit (.int 1)))) := rfl
example : [boa_stmt| while b { skip }] = .while (.var "b") (.lit (.bool true)) .skip := rfl
example : [boa_stmt| r := call f(a, 1 + 2)] =
    .call "r" "f" [.var "a", .binop .add (.lit (.int 1)) (.lit (.int 2))] := rfl
example : [boa_stmt| r := call g()] = .call "r" "g" [] := rfl
example : [boa_stmt| assert not done] = .assert (.unop .not (.var "done")) := rfl

-- programs
def prog : Program := [boa|
  proc inc(x : int) returns (r : int)
    var t : bool
    requires x >= 0
    requires true
    ensures r == x + 1
  {
    r := x + 1
  }
  program main
    var a : int
    var b : int
  requires a >= 0
  ensures b == a + 1
  {
    b := call inc(a);
    skip
  } ]

example : prog.name = "main" := rfl
example : prog.decls = [("a", .int), ("b", .int)] := rfl
example : prog.ensures = .binop .eq (.var "b") (.binop .add (.var "a") (.lit (.int 1))) := rfl
example : prog.body = .seq (.call "b" "inc" [.var "a"]) .skip := rfl
example : prog.procs.map Prod.fst = ["inc"] := rfl
example : (prog.procs.map (·.2.params)) = [[("x", .int)]] := rfl
example : (prog.procs.map (·.2.locals)) = [[("t", .bool)]] := rfl
example : (prog.procs.map (·.2.result)) = [("r", .int)] := rfl
example : (prog.procs.map (·.2.requires)) =
    [.and (.binop .ge (.var "x") (.lit (.int 0))) (.lit (.bool true))] := rfl
example : [boa| program p { }].requires = .lit (.bool true) := rfl
example : [boa| program p { }].body = .skip := rfl

-- boa_vc sees through the embedding
theorem prog_ok : prog.Correct := vcgen_sound _ (by decide) (by boa_vc prog)

#print axioms prog_ok
