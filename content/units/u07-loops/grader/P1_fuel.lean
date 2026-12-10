-- title: The fuel interpreter: `execFuel` and `execFuel_mono`
import Boa

set_option pp.fieldNotation.generalized false

open Boa Expr

-- Outcomes hold stores, which can't be compared with ==, so the tests look inside.
def valAt : Option Outcome → Ident → Option Val
  | some (.normal σ), x => some (σ x)
  | _, _ => none

def errOf : Option Outcome → Option Error
  | some (.error e) => some e
  | _ => none

def finished : Option Outcome → Bool
  | some _ => true
  | none => false

def n (k : Int) : Expr := lit (.int k)
def tt : Expr := lit (.bool true)
def σ₀ : Store := fun x => if x = "n" then .int 10 else if x = "b" then .bool true else .int 0

-- i := 0; s := 0; while i < n { i := i + 1; s := s + i }
def sumLoop : Stmt :=
  .seq (.assign "i" (n 0)) (.seq (.assign "s" (n 0))
    (.while (binop .lt (var "i") (var "n")) tt
      (.seq (.assign "i" (binop .add (var "i") (n 1)))
            (.assign "s" (binop .add (var "s") (var "i"))))))

#guard valAt (execFuel 1000 sumLoop σ₀) "s" == some (.int 55)
#guard valAt (execFuel 1000 sumLoop σ₀) "i" == some (.int 10)
-- a loop whose condition is false at the start doesn't run its body
#guard valAt (execFuel 1000 (.while (lit (.bool false)) tt (.assign "n" (n 0))) σ₀) "n"
  == some (.int 10)
-- the earlier statements still work
#guard valAt (execFuel 1000 (.seq (.assign "x" (n 1)) (.assign "x" (n 2))) σ₀) "x" == some (.int 2)
#guard valAt (execFuel 1000 (.ite (var "b") (.assign "y" (n 1)) (.assign "y" (n 2))) σ₀) "y"
  == some (.int 1)
#guard errOf (execFuel 1000 (.assert (binop .lt (var "n") (n 1))) σ₀) == some .assertFail
-- errors in loops
#guard errOf (execFuel 1000 (.while (var "n") tt .skip) σ₀) == some .typeError
#guard errOf (execFuel 1000 (.while (binop .div (n 1) (n 0)) tt .skip) σ₀) == some .divByZero
#guard errOf (execFuel 1000 (.while tt tt (.assign "x" (binop .mod (n 1) (n 0)))) σ₀)
  == some .divByZero
-- the error happens on the third iteration
#guard errOf (execFuel 1000
  (.while tt tt (.seq (.assign "n" (binop .sub (var "n") (n 1)))
                      (.assert (binop .lt (n 7) (var "n"))))) σ₀) == some .assertFail
-- an error stops the loop
#guard errOf (execFuel 1000 (.seq (.while tt tt (.assert (lit (.bool false))))
  (.assign "x" (binop .div (n 1) (n 0)))) σ₀) == some .assertFail
-- an infinite loop runs out of fuel
#guard !finished (execFuel 1000 (.while tt tt .skip) σ₀)
#guard !finished (execFuel 1000 (.while tt tt (.assign "n" (binop .add (var "n") (n 1)))) σ₀)

theorem check_execFuel_mono :
    ∀ (n m : Nat) (s : Stmt) (σ : Store) (o : Outcome),
      execFuel n s σ = some o → n ≤ m → execFuel m s σ = some o :=
  @execFuel_mono

#print axioms check_execFuel_mono
