-- title: The Hoare rule for calls
import Boa

set_option pp.fieldNotation.generalized false

open Boa

variable {P : PEnv}

-- The definitions must be exactly the ones in the assignment.
example : ∀ (P : PEnv) (p : Proc), ProcCorrect P p = ∀ vs, ValsOk vs p.params →
    holds (callStore p vs) p.requires →
    ∀ o, BigStep P p.body (callStore p vs) o → ∃ σ', o = .normal σ' ∧ holds σ' p.ensures :=
  fun _ _ => rfl
example : ∀ (p : Proc) (vs : List Val),
    callStore p vs = bindParams p.params vs (initStore p.vars) := fun _ _ => rfl

theorem check_transfer : ∀ {P : PEnv} {p : Proc} {vs : List Val} {σf : Store}, ProcOk P p →
    BigStep P p.body (callStore p vs) (.normal σf) →
    (holds σf p.ensures ↔ holds (update (callStore p vs) p.result.1 (σf p.result.1)) p.ensures) :=
  ensures_transfer

theorem check_hoare_call : ∀ (x f : Ident) (args : List Expr) (p : Proc) (Q : Assn),
    PEnvOk P → P f = some p → ProcCorrect P p →
    Hoare P (fun σ => ∃ vs, evalArgs σ args = .ok vs ∧ ValsOk vs p.params ∧
        holds (callStore p vs) p.requires ∧
        ∀ r, r.ty = p.result.2 → holds (update (callStore p vs) p.result.1 r) p.ensures →
          Q (update σ x r))
      (.call x f args) Q := hoare_call

#print axioms check_transfer
#print axioms check_hoare_call
