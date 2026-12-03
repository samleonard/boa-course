-- title: Prove `rev_rev`
import Kite

open Kite.Warmup

theorem check_rev_rev : ∀ {α : Type} (xs : List α), rev (rev xs) = xs :=
  @rev_rev

#print axioms check_rev_rev
