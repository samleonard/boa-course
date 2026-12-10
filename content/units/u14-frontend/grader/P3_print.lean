-- title: The printer
import Boa

set_option pp.fieldNotation.generalized false

open Boa

def roundTrip (src : String) : Bool :=
  match parse src with
  | .ok p =>
    match parse p.print with
    | .ok q => reprStr p == reprStr q
    | .error _ => false
  | .error _ => false

#guard roundTrip "
proc abs(x : int) returns (r : int)
  var t : bool
  requires true
  ensures r >= 0 and (r == x or r == -x)
{
  if x < 0 { r := -x } else { r := x }
}
program main
  var a : int
  var b : int
requires a >= 0 and true
ensures b * b == a * a
{
  b := call abs(a);
  while b > 0 invariant b >= 0 { b := b - 1; assert b >= 0 };
  if b == 0 { skip }
}"
#guard roundTrip "program p var x : int var b : bool {
  x := (1 - 2) - 3 - (4 - 5);
  x := -(x + 1) * -x / (2 % 3);
  b := not (b and b) or not b and (b or b);
  b := ((1 < 2) == (3 >= 4)) != b;
  b := not not b == false
}"
#guard roundTrip "program p { if true { } else if false { skip } else { } }"
#guard roundTrip "program p { x := call f(); y := call g(1, x, -2) }"
