-- title: Assertions and stores: the `holds` lemmas and `fitsAll_iff`
import Boa

set_option pp.fieldNotation.generalized false

open Boa

section
variable (σ : Store) (a b : Expr)
theorem c1 : holds σ (.and a b) ↔ holds σ a ∧ holds σ b := holds_and σ a b
theorem c2 : isFalse σ (.and a b) ↔ isFalse σ a ∨ (holds σ a ∧ isFalse σ b) := isFalse_and σ a b
theorem c3 : holds σ (.or a b) ↔ holds σ a ∨ (isFalse σ a ∧ holds σ b) := holds_or σ a b
theorem c4 : isFalse σ (.or a b) ↔ isFalse σ a ∧ isFalse σ b := isFalse_or σ a b
theorem c5 : holds σ (.unop .not a) ↔ isFalse σ a := holds_not σ a
theorem c6 : isFalse σ (.unop .not a) ↔ holds σ a := isFalse_not σ a
theorem c7 (op : BinOp) : holds σ (.binop op a b) ↔ eval σ (.binop op a b) = .ok (.bool true) :=
  holds_binop σ a b op
theorem c8 (op : BinOp) : isFalse σ (.binop op a b) ↔ eval σ (.binop op a b) = .ok (.bool false) :=
  isFalse_binop σ a b op
theorem c9 (v : Val) : holds σ (.lit v) ↔ v = .bool true := holds_lit σ v
theorem c10 (v : Val) : isFalse σ (.lit v) ↔ v = .bool false := isFalse_lit σ v
theorem c11 (x : Ident) : holds σ (.var x) ↔ σ x = .bool true := holds_var σ x
theorem c12 (x : Ident) : isFalse σ (.var x) ↔ σ x = .bool false := isFalse_var σ x
end

-- They must be simp lemmas.
example (σ : Store) (a b : Expr) : holds σ (.and a (.unop .not b)) ↔ holds σ a ∧ isFalse σ b := by
  simp

-- The definitions must be exactly the ones in the assignment.
example : ∀ ds F, fitsAll ds F = forallVals ds (fun _ => .int 0) F := fun _ _ => rfl
example : ∀ F, forallOfTy .int F = ∀ n : Int, F (.int n) := fun _ => rfl
example : ∀ F, forallOfTy .bool F = ∀ b : Bool, F (.bool b) := fun _ => rfl
example : ∀ σ F, forallVals [] σ F = F σ := fun _ _ => rfl
example : ∀ x τ ds σ F, forallVals ((x, τ) :: ds) σ F =
    forallOfTy τ (fun v => forallVals ds (update σ x v) F) := fun _ _ _ _ _ => rfl

theorem check_fitsAll_iff : ∀ (ds : List (Ident × Ty)), (ds.map Prod.fst).Nodup →
    ∀ (F : Store → Prop), fitsAll ds F ↔ ∀ σ, Fits ds σ → F σ := @fitsAll_iff

#print axioms c1
#print axioms c2
#print axioms c3
#print axioms c4
#print axioms c5
#print axioms c6
#print axioms c9
#print axioms c10
#print axioms c11
#print axioms c12
#print axioms check_fitsAll_iff
