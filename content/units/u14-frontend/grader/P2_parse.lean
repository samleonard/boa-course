-- title: The parser
import Boa

set_option pp.fieldNotation.generalized false

open Boa

def sameAs (src : String) (q : Program) : Bool :=
  match parse src with
  | .ok p => reprStr p == reprStr q
  | .error _ => false

def fails (src : String) : Bool :=
  match parse src with
  | .ok _ => false
  | .error _ => true

#guard sameAs "
# Sum of 1..n
program sum
  var n : int
  var i : int
  var s : int
requires n >= 0
ensures 2 * s == n * (n + 1)
{
  i := 0;
  s := 0;
  while i < n
    invariant 0 <= i and i <= n
    invariant 2 * s == i * (i + 1)   # a comment
  {
    i := i + 1;
    s := s + i
  }
}" [boa|
  program sum
    var n : int
    var i : int
    var s : int
  requires n >= 0
  ensures 2 * s == n * (n + 1)
  {
    i := 0;
    s := 0;
    while i < n
      invariant 0 <= i and i <= n
      invariant 2 * s == i * (i + 1)
    {
      i := i + 1;
      s := s + i
    }
  } ]

#guard sameAs "
proc abs(x : int) returns (r : int)
  requires true
  ensures r >= 0 and (r == x or r == -x)
{
  if x < 0 { r := -x } else { r := x }
}
proc two() returns (r : bool) { r := true }
program main
  var a : int
  var b : int
ensures b * b == a * a
{
  b := call abs(a);
}" [boa|
  proc abs(x : int) returns (r : int)
    requires true
    ensures r >= 0 and (r == x or r == -x)
  {
    if x < 0 { r := -x } else { r := x }
  }
  proc two() returns (r : bool) { r := true }
  program main
    var a : int
    var b : int
  ensures b * b == a * a
  {
    b := call abs(a);
  } ]

#guard sameAs "program p var x : int{x:=--3%2-1*4;assert not x==1 or x<2 and x>=0}"
  [boa| program p var x : int { x := - - 3 % 2 - 1 * 4; assert not x == 1 or x < 2 and x >= 0 } ]
#guard sameAs "program p { if true { skip } else if false { skip; } else {} ; }"
  [boa| program p { if true { skip } else if false { skip; } else {}; } ]
#guard sameAs "program p { x_1 := (((a))) != b }" [boa| program p { x_1 := a != b } ]

#guard fails "program p { x := }"
#guard fails "program p { x := 1 } extra"
#guard fails "program p { x := 1 $ }"
#guard fails "program p { x := 1 < 2 < 3 }"        -- comparisons don't chain
#guard fails "program p { x := 1; ; }"
#guard fails "program p { while := 1 }"            -- keywords aren't identifiers
#guard fails "program p var x : float { }"
#guard fails "proc f(x : int) { } program p { }"   -- no returns
#guard fails "program p { x = 1 }"
