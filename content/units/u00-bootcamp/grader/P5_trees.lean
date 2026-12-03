-- title: Trees: `mirror`, `size`, `mirror_mirror`, `size_mirror`
import Kite

open Kite.Warmup

def sample : Tree Nat := .node (.node .leaf 1 .leaf) 2 (.node .leaf 3 (.node .leaf 4 .leaf))

example : size (Tree.leaf : Tree Nat) = 0 := rfl
example : size sample = 4 := rfl
example : mirror sample = .node (.node (.node .leaf 4 .leaf) 3 .leaf) 2 (.node .leaf 1 .leaf) := rfl

theorem check_mirror_mirror : ∀ {α : Type} (t : Tree α), mirror (mirror t) = t :=
  @mirror_mirror

theorem check_size_mirror : ∀ {α : Type} (t : Tree α), size (mirror t) = size t :=
  @size_mirror

#print axioms check_mirror_mirror
#print axioms check_size_mirror
