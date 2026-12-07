# Assignment 2: A stack machine and the first compiler

You'll compile Boa-Arith expressions to code for a small stack machine, a
cut-down version of the BVM in LANGUAGE.md §7, and prove the compiler correct.

Put this unit's work in a new module, for example `Boa/Compile.lean`, that
imports your Unit 1 module (`import Boa.Arith`), and import it from `Boa.lean`.
You'll reuse `Expr`, `Env` and `eval` from Unit 1, so keep them as they are.

## The machine

The machine has a **stack** of integers (a `List Int`, with the top of the
stack at the head) and runs a list of instructions from left to right. Each
instruction:

| Instruction | Effect |
|---|---|
| `push n` | push `n` |
| `load x` | push `env x`, the value of variable `x` (the environment is read-only) |
| `add`, `sub`, `mul` | pop `b`, then pop `a`; push `a + b`, `a - b` or `a * b` |
| `neg` | pop `a`; push `-a` |

Note the operand order: `b` is on **top**, so `[.push 7, .push 2, .sub]` leaves
`5`, not `-5`.

If an instruction needs more values than the stack has (a **stack underflow**),
the machine fails: `exec` returns `none`, whatever instructions remain.
Otherwise, when the instructions run out, it returns `some` of the final stack.

## Required interface

As before, names, argument order and types must match exactly.

```lean
namespace Boa

-- [study]
inductive Instr where
  | push (n : Int)
  | load (x : String)
  | add
  | sub
  | mul
  | neg
  deriving Repr, DecidableEq

-- [study]
def exec (env : Env) : List Instr → List Int → Option (List Int) := sorry

-- [study]
def compile : Expr → List Instr := sorry

-- [study]
theorem exec_compile_append (env : Env) (e : Expr) (is : List Instr) (s : List Int) :
    exec env (compile e ++ is) s = exec env is (eval env e :: s) := sorry

-- [study]
theorem exec_compile (env : Env) (e : Expr) :
    exec env (compile e) [] = some [eval env e] := sorry

-- [study]
theorem exec_append (env : Env) (is₁ is₂ : List Instr) (s : List Int) :
    exec env (is₁ ++ is₂) s = (exec env is₁ s).bind (exec env is₂) := sorry

-- [study]
def height : List Instr → Nat → Option Nat := sorry

-- [study]
theorem height_compile (e : Expr) (n : Nat) :
    height (compile e) n = some (n + 1) := sorry

-- [study]
theorem exec_of_height (env : Env) (is : List Instr) (s : List Int) (m : Nat)
    (h : height is s.length = some m) :
    ∃ s', exec env is s = some s' ∧ s'.length = m := sorry

end Boa
```

`Instr` has constructors called `add`, `sub`, `mul` and `neg`, and so does
`Expr`. That's fine inside `namespace Boa`: `.add` resolves from the expected
type, and you can always write `Instr.add` or `Expr.add` in full.

## Problems

### P1 ★: `exec` and `compile`

Write `exec` to the table above. Then write `compile`, which produces code that
leaves the value of the expression on the stack. It must produce exactly this
code (**postfix order**, children left to right):

- `compile (num n)` is `[push n]`, and `compile (var x)` is `[load x]`;
- `compile (neg e)` is the code for `e`, then `neg`;
- `compile (add a b)` is the code for `a`, then the code for `b`, then `add`,
  and likewise for `sub` and `mul`.

For example, `compile (mul (add (num 1) (num 2)) (neg (var "y")))` is
`[push 1, push 2, add, load "y", neg, mul]`.

### P2 ★★: the compiler is correct

Prove `exec_compile_append`, then `exec_compile` as a corollary.

Before you start, **try proving `exec_compile` directly by induction on `e`**,
and look at the `add` case. It should get stuck. Work out why the induction
hypotheses don't help, then see how the general statement fixes that. This is
the main point of the unit.

*Hint:* in the induction, generalize over everything the recursive cases
change. `simp` knows that `++` is associative (`List.append_assoc`) and that
`(a :: l) ++ m = a :: (l ++ m)`.

### P3 ★★: running code in pieces

Prove `exec_append`: running `is₁ ++ is₂` is the same as running `is₁`, then,
if it didn't fail, running `is₂` on the stack it left. (`exec_compile_append`
didn't need this lemma, but later units will.)

*Hint:* for the instructions that pop, you'll need cases on the shape of the
stack. See "Case analysis on the shape of a list" in the lecture.

### P4 ★★: checking stack heights without running the code

`height is n` simulates `is` on a stack of height `n` while tracking only the
**height**, not the values. It returns `none` if some instruction would
underflow, and otherwise `some` of the final height. It never looks at `env`
and never does arithmetic on values, so it's a **static** check: it works
before you know the inputs.

For example, `height [push 1, load "x", add] 0` is `some 1`, and
`height [mul] 1` is `none`.

*Hint:* matching on a `Nat` with patterns `n + 1` and `n + 2` works the same
way as matching a list on `a :: s` and `b :: a :: s`.

Then prove `height_compile`: compiled code always adds exactly one value to
whatever stack it starts with. You'll need the same trick as in P2.

### P5 ★★★: the static check is sound

Prove `exec_of_height`: if `height` says code runs from a stack of this height
and ends at height `m`, then actually running it, with **any** values in the
stack and **any** environment, succeeds and leaves a stack of height `m`.

Together with P4, this gives a second proof that compiled code never
underflows, one that works for any code accepted by the check, not just
compiler output. This is the basic shape of a **type soundness** theorem: a
static check about the program guarantees something about every run of it.
You'll see it again in Unit 5.

*Hint:* induction on `is`, generalizing what changes from step to step. In
each case, the hypothesis `h` tells you the stack is long enough. For the
`none` cases, `simp [height] at h` should derive a contradiction.

## Submitting

Commit, then click **Submit HEAD**.
