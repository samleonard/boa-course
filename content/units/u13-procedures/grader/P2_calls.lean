-- title: Running and typing calls
import Boa

set_option pp.fieldNotation.generalized false

open Boa

def valAt : Option Outcome → Ident → Option Val
  | some (.normal σ), x => some (σ x)
  | _, _ => none

def errOf : Option Outcome → Option Error
  | some (.error e) => some e
  | _ => none

def k (n : Int) : Expr := .lit (.int n)
def σ₀ : Store := fun x => if x = "a" then .int 7 else .int 0

-- twice(x) returns r: r := x + x. It also has a local `t` that it reads.
def twice : Proc :=
  { params := [("x", .int)], locals := [("t", .int), ("f", .bool)], result := ("r", .int),
    requires := .lit (.bool true), ensures := .lit (.bool true),
    body := .seq (.assign "r" (.binop .add (.var "x") (.var "x")))
      (.seq (.assign "r" (.binop .add (.var "r") (.var "t")))   -- locals start at their default
        (.ite (.var "f") (.assign "r" (k 0)) .skip)) }
-- peek() returns r: r := a, where `a` is the caller's variable, which it can't see
def peek : Proc :=
  { params := [], locals := [], result := ("r", .int),
    requires := .lit (.bool true), ensures := .lit (.bool true), body := .assign "r" (.var "a") }
-- down(n) returns r: recursive, r := 0 after n calls
def down : Proc :=
  { params := [("n", .int)], locals := [], result := ("r", .int),
    requires := .lit (.bool true), ensures := .lit (.bool true),
    body := .ite (.binop .le (.var "n") (k 0)) (.assign "r" (k 0))
      (.call "r" "down" [.binop .sub (.var "n") (k 1)]) }
-- divide(x, y) returns r: r := x / y
def divide : Proc :=
  { params := [("x", .int), ("y", .int)], locals := [], result := ("r", .int),
    requires := .lit (.bool true), ensures := .lit (.bool true),
    body := .assign "r" (.binop .div (.var "x") (.var "y")) }

def P₀ : PEnv := fun f =>
  if f = "twice" then some twice else if f = "peek" then some peek
  else if f = "down" then some down else if f = "divide" then some divide else none

-- the result comes back; the caller's other variables are unchanged
#guard valAt (execFuel P₀ 10 (.call "b" "twice" [.var "a"]) σ₀) "b" == some (.int 14)
#guard valAt (execFuel P₀ 10 (.call "b" "twice" [.var "a"]) σ₀) "a" == some (.int 7)
-- the callee's store is its own: other names hold int 0
#guard valAt (execFuel P₀ 10 (.call "b" "peek" []) σ₀) "b" == some (.int 0)
-- recursion, and running out of fuel
#guard valAt (execFuel P₀ 50 (.call "b" "down" [k 5]) σ₀) "b" == some (.int 0)
#guard (execFuel P₀ 3 (.call "b" "down" [k 5]) σ₀).isNone
-- errors: in the arguments (first one wins), in the body, and bad calls
#guard errOf (execFuel P₀ 10 (.call "b" "divide" [.binop .div (k 1) (k 0), .var "nope"]) σ₀) ==
  some .divByZero
#guard errOf (execFuel P₀ 10 (.call "b" "divide" [k 1, .unop .not (k 1)]) σ₀) ==
  some .typeError
#guard errOf (execFuel P₀ 10 (.call "b" "divide" [k 1, k 0]) σ₀) == some .divByZero
#guard errOf (execFuel P₀ 10 (.call "b" "divide" [k 1]) σ₀) == some .typeError
#guard errOf (execFuel P₀ 10 (.call "b" "nope" []) σ₀) == some .typeError

-- type checking calls
def Γ : Ctx := fun x => if x = "a" ∨ x = "b" then some .int else if x = "c" then some .bool
  else none
#guard checkStmt P₀ Γ (.call "b" "twice" [.var "a"])
#guard checkStmt P₀ Γ (.call "b" "divide" [.var "a", k 2])
#guard !checkStmt P₀ Γ (.call "c" "twice" [.var "a"])       -- wrong result type
#guard !checkStmt P₀ Γ (.call "b" "twice" [.var "c"])       -- wrong argument type
#guard !checkStmt P₀ Γ (.call "b" "twice" [])               -- too few arguments
#guard !checkStmt P₀ Γ (.call "b" "twice" [.var "a", k 1])  -- too many
#guard !checkStmt P₀ Γ (.call "b" "nope" [])                -- no such procedure
#guard !checkStmt P₀ Γ (.call "z" "peek" [])                -- undeclared target

theorem check_mono : ∀ (P : PEnv) (n m : Nat) (s : Stmt) (σ : Store) (o : Outcome),
    execFuel P n s σ = some o → n ≤ m → execFuel P m s σ = some o := execFuel_mono
theorem check_sound : ∀ (P : PEnv) (n : Nat) (s : Stmt) (σ : Store) (o : Outcome),
    execFuel P n s σ = some o → BigStep P s σ o := execFuel_sound
theorem check_adequate : ∀ (P : PEnv) (s : Stmt) (σ : Store) (o : Outcome),
    BigStep P s σ o → ∃ n, execFuel P n s σ = some o := execFuel_adequate
theorem check_det : ∀ {P : PEnv} {s : Stmt} {σ : Store} {o₁ o₂ : Outcome},
    BigStep P s σ o₁ → BigStep P s σ o₂ → o₁ = o₂ := bigStep_det
theorem check_checkStmt : ∀ (P : PEnv) (Γ : Ctx) (s : Stmt), checkStmt P Γ s = true →
    StmtOk P Γ s := checkStmt_sound
theorem check_args : ∀ {Γ : Ctx} {σ : Store} {args : List Expr} {ps : List (Ident × Ty)},
    ArgsOk Γ args ps → StoreOk Γ σ →
    evalArgs σ args ≠ .error .typeError ∧ ∀ vs, evalArgs σ args = .ok vs → ValsOk vs ps :=
  evalArgs_typed
theorem check_typed : ∀ (P : PEnv) (Γ : Ctx) (s : Stmt) (σ : Store) (o : Outcome),
    PEnvOk P → StmtOk P Γ s → StoreOk Γ σ → BigStep P s σ o →
    o ≠ .error .typeError ∧ ∀ σ', o = .normal σ' → StoreOk Γ σ' := bigStep_typed
theorem check_unchanged : ∀ {P : PEnv} {s : Stmt} {σ σ' : Store} {x : Ident},
    BigStep P s σ (.normal σ') → x ∉ assigns s → σ' x = σ x := bigStep_unchanged

#print axioms check_mono
#print axioms check_sound
#print axioms check_adequate
#print axioms check_det
#print axioms check_checkStmt
#print axioms check_args
#print axioms check_typed
#print axioms check_unchanged
