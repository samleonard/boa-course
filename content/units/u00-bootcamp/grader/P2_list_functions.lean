-- title: `app`, `rev` and `len` on test inputs
import Kite

open Kite.Warmup

example : app ([] : List Nat) [] = [] := rfl
example : app [1, 2] [3, 4] = [1, 2, 3, 4] := rfl
example : app ([] : List Nat) [5] = [5] := rfl
example : rev ([] : List Nat) = [] := rfl
example : rev [1, 2, 3] = [3, 2, 1] := rfl
example : len ([] : List Nat) = 0 := rfl
example : len [7, 7, 7] = 3 := rfl
