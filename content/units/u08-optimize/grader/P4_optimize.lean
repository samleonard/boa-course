-- title: The optimizer: `optimize`, `optimize_correct` and `optimize_typed`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

-- `Stmt` has no `==`, so the tests look at the shape of the result.
def isSkip : Stmt → Bool
  | .skip => true
  | _ => false

def assignOf : Stmt → Option (Ident × Expr)
  | .assign x e => some (x, e)
  | _ => none

def iteCond : Stmt → Option Expr
  | .ite c _ _ => some c
  | _ => none

def whileParts : Stmt → Option (Expr × Expr)
  | .while c inv _ => some (c, inv)
  | _ => none

def assertOf : Stmt → Option Expr
  | .assert e => some e
  | _ => none

def whileBody : Stmt → Option Stmt
  | .while _ _ s => some s
  | _ => none

def seqParts : Stmt → Option (Stmt × Stmt)
  | .seq s₁ s₂ => some (s₁, s₂)
  | _ => none

def n (k : Int) : Expr := lit (.int k)
def bl (b : Bool) : Expr := lit (.bool b)
def one_lt_two : Expr := binop .lt (n 1) (n 2)

-- expressions are simplified
#guard assignOf (optimize (.assign "x" (binop .add (n 1) (n 2)))) == some ("x", n 3)
#guard assertOf (optimize (.assert one_lt_two)) == some (bl true)
-- `if` with a known condition is pruned
#guard assignOf (optimize (.ite one_lt_two (.assign "x" (n 1)) (.assign "x" (n 2))))
  == some ("x", n 1)
#guard assignOf (optimize (.ite (unop .not one_lt_two) (.assign "x" (n 1)) (.assign "x" (n 2))))
  == some ("x", n 2)
-- the surviving branch is optimized too
#guard assignOf (optimize (.ite (bl true) (.assign "x" (binop .mul (n 2) (n 3))) .skip))
  == some ("x", n 6)
-- an unknown condition is kept, simplified
#guard iteCond (optimize (.ite (Expr.and (bl true) (var "b")) .skip .skip)) ==
  some (simplify (Expr.and (bl true) (var "b")))
-- a condition that fails is kept: pruning it would hide the error
#guard (iteCond (optimize (.ite (binop .lt (binop .div (n 1) (n 0)) (n 2)) .skip .skip))).isSome
-- `while false` is removed
#guard isSkip (optimize (.while (binop .lt (n 2) (n 1)) (bl true) (.assign "x" (n 1))))
-- other loops are kept, with the condition simplified and the invariant unchanged
#guard whileParts (optimize (.while (binop .lt (var "i") (binop .add (n 1) (n 1)))
    (binop .le (var "i") (binop .add (n 1) (n 1))) .skip))
  == some (binop .lt (var "i") (n 2), binop .le (var "i") (binop .add (n 1) (n 1)))
#guard (whileParts (optimize (.while (bl true) (bl true) .skip))).isSome
-- recursion goes inside sequences and loops
#guard (seqParts (optimize (.seq (.assign "x" (binop .add (n 1) (n 1))) .skip))).map
  (fun p => assignOf p.1) == some (some ("x", n 2))
#guard Option.bind (whileBody (optimize
  (.while (var "b") (bl true) (.assign "x" (binop .add (n 1) (n 1)))))) assignOf == some ("x", n 2)

theorem check_optimize_correct : ∀ (s : Stmt), Equiv (optimize s) s := @optimize_correct

theorem check_optimize_typed :
    ∀ (Γ : Ctx) (s : Stmt), StmtOk Γ s → StmtOk Γ (optimize s) :=
  @optimize_typed

#print axioms check_optimize_correct
#print axioms check_optimize_typed
