-- title: Types of values and operators, and the checker: `typeOf`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

def n (k : Int) : Expr := lit (.int k)
def t : Expr := lit (.bool true)

def Γ : Ctx := fun x => if x = "x" then some .int else if x = "b" then some .bool else none

#guard Val.ty (.int 3) == .int
#guard Val.ty (.bool false) == .bool

#guard UnOp.ty .neg .int == some .int
#guard UnOp.ty .neg .bool == none
#guard UnOp.ty .not .bool == some .bool
#guard UnOp.ty .not .int == none

#guard BinOp.ty .add .int .int == some .int
#guard BinOp.ty .mod .int .int == some .int
#guard BinOp.ty .add .bool .int == none
#guard BinOp.ty .sub .int .bool == none
#guard BinOp.ty .lt .int .int == some .bool
#guard BinOp.ty .ge .int .int == some .bool
#guard BinOp.ty .le .bool .bool == none
#guard BinOp.ty .eq .int .int == some .bool
#guard BinOp.ty .eq .bool .bool == some .bool
#guard BinOp.ty .ne .bool .bool == some .bool
#guard BinOp.ty .eq .int .bool == none
#guard BinOp.ty .ne .bool .int == none

#guard typeOf Γ (n 1) == some .int
#guard typeOf Γ t == some .bool
#guard typeOf Γ (var "x") == some .int
#guard typeOf Γ (var "b") == some .bool
#guard typeOf Γ (var "y") == none
#guard typeOf Γ (binop .add (var "x") (n 1)) == some .int
#guard typeOf Γ (binop .add (var "b") (n 1)) == none
#guard typeOf Γ (binop .add (n 1) (var "y")) == none
#guard typeOf Γ (binop .lt (var "x") (n 1)) == some .bool
#guard typeOf Γ (binop .eq (var "b") t) == some .bool
#guard typeOf Γ (binop .eq (var "x") t) == none
#guard typeOf Γ (unop .neg (var "x")) == some .int
#guard typeOf Γ (unop .not (var "x")) == none
#guard typeOf Γ (unop .not (binop .le (var "x") (n 0))) == some .bool
#guard typeOf Γ (.and (var "b") (binop .lt (var "x") (n 1))) == some .bool
#guard typeOf Γ (.and (var "b") (var "x")) == none
#guard typeOf Γ (.and (var "x") (var "b")) == none
#guard typeOf Γ (.or t (var "b")) == some .bool
#guard typeOf Γ (.or (n 0) (var "b")) == none
-- division by zero is a run-time error, not a type error
#guard typeOf Γ (binop .div (n 1) (n 0)) == some .int
