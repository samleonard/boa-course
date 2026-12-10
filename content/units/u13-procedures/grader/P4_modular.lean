-- title: Modular soundness
import Boa

set_option pp.fieldNotation.generalized false

open Boa

-- The definitions must be exactly the ones in the assignment.
example : ∀ (P : PEnv) (p : Proc), ProcVerified P p =
    (vc P p.vars p.body (holds · p.ensures) ∧
      forallVals p.params (initStore p.vars)
        (fun σ => holds σ p.requires → wp P p.body (holds · p.ensures) σ)) := fun _ _ => rfl
example : ∀ (p : Program), p.VCs = ((∀ q ∈ p.procs, ProcVerified p.penv q.2) ∧
    vc p.penv p.decls p.body (holds · p.ensures) ∧
    fitsAll p.decls (fun σ => holds σ p.requires → wp p.penv p.body (holds · p.ensures) σ)) :=
  fun _ => rfl
example : ∀ (P : PEnv) x f args Q σ, wp P (.call x f args) Q σ =
    match P f, evalArgs σ args with
    | some p, .ok vs =>
      holds (callStore p vs) p.requires ∧
      forallOfTy p.result.2 (fun r =>
        holds (update (callStore p vs) p.result.1 r) p.ensures → Q (update σ x r))
    | _, _ => False := fun _ _ _ _ _ _ => rfl

-- well-formed procedures
def mk (ps ls : List (Ident × Ty)) (r : Ident × Ty) (req ens : Expr) (b : Stmt) : Proc :=
  { params := ps, locals := ls, result := r, requires := req, ensures := ens, body := b }
def tt : Expr := .lit (.bool true)
def P₀ : PEnv := fun _ => none
#guard checkProc P₀ (mk [("x", .int)] [("t", .int)] ("r", .int) tt
  (.binop .eq (.var "r") (.var "x")) (.seq (.assign "t" (.var "x")) (.assign "r" (.var "t"))))
-- names must be distinct
#guard !checkProc P₀ (mk [("x", .int)] [("x", .int)] ("r", .int) tt tt .skip)
#guard !checkProc P₀ (mk [("x", .int)] [] ("x", .int) tt tt .skip)
-- the body can't assign a parameter
#guard !checkProc P₀ (mk [("x", .int)] [] ("r", .int) tt tt (.assign "x" (.lit (.int 1))))
-- ensures may mention only parameters and the result
#guard !checkProc P₀ (mk [("x", .int)] [("t", .int)] ("r", .int) tt
  (.binop .eq (.var "t") (.var "x")) .skip)
-- contract and body are typed
#guard !checkProc P₀ (mk [("x", .int)] [] ("r", .int) (.var "x") tt .skip)
#guard !checkProc P₀ (mk [("x", .int)] [] ("r", .int) tt tt (.assign "r" tt))

theorem check_vcgen_sound : ∀ (p : Program), p.check = true → p.VCs → p.Correct := vcgen_sound
theorem check_procs_correct : ∀ (p : Program), p.check = true → p.VCs →
    ∀ f q, p.penv f = some q → ProcCorrect p.penv q := procs_correct

-- Your boa_vc, on programs with procedures.
def maxProc : Proc where
  params := [("x", .int), ("y", .int)]
  locals := []
  result := ("m", .int)
  requires := tt
  ensures := .and (.and (.binop .ge (.var "m") (.var "x")) (.binop .ge (.var "m") (.var "y")))
    (.or (.binop .eq (.var "m") (.var "x")) (.binop .eq (.var "m") (.var "y")))
  body := .ite (.binop .ge (.var "x") (.var "y")) (.assign "m" (.var "x")) (.assign "m" (.var "y"))

def max3 : Program where
  name := "main"
  procs := [("max", maxProc)]
  decls := [("a", .int), ("b", .int), ("c", .int), ("t", .int)]
  requires := tt
  ensures := .and (.binop .ge (.var "t") (.var "a"))
    (.and (.binop .ge (.var "t") (.var "b")) (.binop .ge (.var "t") (.var "c")))
  body := .seq (.call "t" "max" [.var "a", .var "b"]) (.call "t" "max" [.var "t", .var "c"])

theorem max3_ok : max3.Correct := vcgen_sound _ (by decide) (by boa_vc max3 maxProc tt)

-- recursive, with a loop in the caller
def countProc : Proc where
  params := [("n", .int)]
  locals := []
  result := ("r", .int)
  requires := .binop .ge (.var "n") (.lit (.int 0))
  ensures := .binop .eq (.var "r") (.var "n")
  body := .ite (.binop .eq (.var "n") (.lit (.int 0))) (.assign "r" (.lit (.int 0)))
    (.seq (.call "r" "count" [.binop .sub (.var "n") (.lit (.int 1))])
      (.assign "r" (.binop .add (.var "r") (.lit (.int 1)))))

def countMain : Program where
  name := "main"
  procs := [("count", countProc)]
  decls := [("i", .int), ("s", .int)]
  requires := tt
  ensures := .binop .eq (.var "s") (.lit (.int 6))
  body := .seq (.assign "i" (.lit (.int 0))) (.seq (.assign "s" (.lit (.int 0)))
    (.while (.binop .lt (.var "i") (.lit (.int 4)))
      (.and (.and (.and (.binop .le (.lit (.int 0)) (.var "i")) (.binop .le (.var "i") (.lit (.int 4))))
          (.binop .ge (.var "s") (.lit (.int 0))))
        (.binop .eq (.binop .mul (.lit (.int 2)) (.var "s"))
          (.binop .mul (.var "i") (.binop .sub (.var "i") (.lit (.int 1))))))
      (.seq (.call "s" "count" [.binop .add (.var "s") (.var "i")])
        (.assign "i" (.binop .add (.var "i") (.lit (.int 1)))))))

theorem countMain_ok : countMain.Correct := vcgen_sound _ (by decide) (by boa_vc countMain countProc tt)

#print axioms check_vcgen_sound
#print axioms check_procs_correct
#print axioms max3_ok
#print axioms countMain_ok
