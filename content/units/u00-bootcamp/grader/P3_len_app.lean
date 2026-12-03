-- title: Prove `len_app`
import Kite

open Kite.Warmup

theorem check_len_app :
    ∀ {α : Type} (xs ys : List α), len (app xs ys) = len xs + len ys :=
  @len_app

#print axioms check_len_app
