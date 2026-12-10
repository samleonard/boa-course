# Lecture 13: Procedures and contracts

Boa programs so far are one block of code. This unit adds procedures: named,
possibly recursive, each with its own variables and a contract. The
interesting part is verification. Each procedure is checked **once**, against
its own contract, and every call is checked against the callee's contract,
never its body. That's **modular verification**, and it's what makes
verifying large programs possible.

The lecture uses a tiny language: a counter that can be incremented, and
named procedures that can be called.

## A procedure environment

The semantics needs to know what each name means. It gets an **environment**,
a function from names to bodies, as an argument:

```lean
inductive Op where
  | skip
  | add (n : Nat)
  | seq (a b : Op)
  | call (f : String)

abbrev Env := String → Option Op

inductive Exec (E : Env) : Op → Nat → Nat → Prop where
  | skip (x : Nat) : Exec E .skip x x
  | add (n x : Nat) : Exec E (.add n) x (x + n)
  | seq (a b : Op) (x y z : Nat) : Exec E a x y → Exec E b y z → Exec E (.seq a b) x z
  | call (f : String) (body : Op) (x y : Nat) :
      E f = some body → Exec E body x y → Exec E (.call f) x y
```

The `call` rule runs the body as a premise. That's all recursion needs: a
procedure that calls itself has a derivation as long as the recursion
stops. If it never stops, there is no derivation:

```lean
def loopEnv : Env := fun f => if f = "loop" then some (.call "loop") else none

theorem loop_diverges (x y : Nat) : ¬ Exec loopEnv (.call "loop") x y := by
  intro h
  generalize hc : Op.call "loop" = op at h
  induction h with
  | call f body x y hf _ ih =>
    cases hc
    simp [loopEnv] at hf
    exact ih hf
  | _ => cases hc
```

Adding the environment is a mechanical change: every relation and function
that runs statements (`BigStep`, `execFuel`, `Equiv`, `Hoare`, `wp`) gets an
extra argument, `P : PEnv`, and passes it along. The fuel interpreter needs no
new idea. A call spends one unit of fuel, like a loop iteration.

## Local scope

In Boa, a procedure has its own store: its parameters, its locals and its
result variable. It can't see the caller's variables, and the caller gets
back only the result. So `x := call f(a)` changes only `x`. That's what makes
contracts enough. The caller knows exactly what a call can change, so it
needs no "frame condition" saying what stays the same.

## Contracts

A **contract** is a precondition, about the arguments, and a postcondition,
relating the arguments to the result. For the counter language, both are
about numbers:

```lean
structure Spec where
  pre : Nat → Prop
  post : Nat → Nat → Prop   -- starting value, final value

def wpS (S : String → Spec) : Op → (Nat → Prop) → (Nat → Prop)
  | .skip, Q => Q
  | .add n, Q => fun x => Q (x + n)
  | .seq a b, Q => wpS S a (wpS S b Q)
  | .call f, Q => fun x => (S f).pre x ∧ ∀ y, (S f).post x y → Q y
```

The weakest precondition of a call uses **only the contract**: the
precondition must hold, and whatever the result is, if it satisfies the
postcondition, then `Q` holds. The body doesn't appear. An environment is
verified when each body meets its contract, with the calls inside it
judged by their contracts:

```lean
def EnvVerified (E : Env) (S : String → Spec) : Prop :=
  ∀ f body, E f = some body → ∀ x, (S f).pre x → wpS S body ((S f).post x) x
```

## Why it's sound, even with recursion

The soundness proof looks circular. To verify a call to `f`, it assumes
that `f` meets its contract, and that's what is being proved. It isn't
circular, because of how the induction goes:

```lean
theorem wpS_sound {E : Env} {S : String → Spec} (hE : EnvVerified E S)
    {op : Op} {x y : Nat} (h : Exec E op x y) : ∀ Q, wpS S op Q x → Q y := by
  induction h with
  | skip => exact fun Q hq => hq
  | add => exact fun Q hq => hq
  | seq a b x y z _ _ iha ihb => exact fun Q hq => ihb Q (iha _ hq)
  | call f body x y hf _ ih =>
    intro Q ⟨hpre, hpost⟩
    exact hpost y (ih _ (hE f body hf x hpre))
```

The induction is on the **derivation** of the run. In the `call` case, the
run of the body is a **sub-derivation**, so the induction hypothesis already
covers it. Each use of a contract is justified by a strictly smaller run.
Recursion is fine because every finished run is a finite derivation.

Using it:

```lean
def fiveEnv : Env := fun f =>
  if f = "addFive" then some (.add 5)
  else if f = "addTen" then some (.seq (.call "addFive") (.call "addFive"))
  else none

def fiveSpec : String → Spec := fun f =>
  if f = "addFive" then ⟨fun _ => True, fun x y => y = x + 5⟩
  else if f = "addTen" then ⟨fun _ => True, fun x y => y = x + 10⟩
  else ⟨fun _ => False, fun _ _ => True⟩

theorem five_verified : EnvVerified fiveEnv fiveSpec := by
  intro f body hf x hpre
  simp only [fiveEnv] at hf
  split at hf
  · cases hf; subst_vars; simp [wpS, fiveSpec]
  · split at hf
    · cases hf; subst_vars; simp [wpS, fiveSpec]
    · cases hf

example (x y : Nat) (h : Exec fiveEnv (.call "addTen") x y) : y = x + 10 :=
  wpS_sound five_verified h (fun y => y = x + 10) (by simp [wpS, fiveSpec])
```

## Partial correctness

The same argument has a catch. A procedure whose body just calls itself
"meets" any contract, even one with postcondition `False`:

```lean
def loopSpec : String → Spec := fun _ => ⟨fun _ => True, fun _ _ => False⟩

theorem loop_verified : EnvVerified loopEnv loopSpec := by
  intro f body hf x _
  simp only [loopEnv] at hf
  split at hf
  · cases hf; simp [wpS, loopSpec]
  · cases hf

```

That's not a bug. The theorem says "**if** a run finishes, it ends in the
postcondition", and this procedure's runs never finish. It's the same
partial correctness as for loops. Real tools (Dafny, for example) also
require recursive procedures to have a `decreases` clause, which rules this
out. That's the Unit 12 challenge, applied to calls.

## Contracts in Boa

Boa's contracts are Boa expressions, evaluated in the procedure's store.
`requires` is evaluated in the starting store, built from the arguments.
`ensures` raises a question: it's evaluated in the **final** store of the
callee, but the caller never sees that store. It only knows the arguments
and the result.

The fix is a restriction: `ensures` may mention only the parameters and the
result. The body never assigns a parameter, so in the final store the
parameters still hold the arguments. So `ensures` gives the same answer in
the final store as in "the starting store, with the result filled in", and
the caller can build that store. The fact that an expression depends only
on its free variables is `eval_agree`, from Unit 3.

## Reading

- K. R. M. Leino, "Dafny: An Automatic Program Verifier for Functional
  Correctness" (LPAR 2010), for how a real tool does it.
