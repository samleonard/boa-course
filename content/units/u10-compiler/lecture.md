# Lecture 10: Compiling to a machine

A compiler translates a program into code for a machine, and **compiler
correctness** says the code does what the program does. This unit compiles
Boa to the Boa Virtual Machine (LANGUAGE.md §7), a stack machine with a
program counter and jumps, and proves it correct for every run that ends.

The examples compile the bank-account language to a small machine of its own.
They use Lecture 7's `Cmd`, `Result` and `Runs`, and Lecture 9's `Star`:

```lean
inductive Star {α : Type} (r : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Star r a a
  | step (a b c : α) : r a b → Star r b c → Star r a c

theorem Star.single {α : Type} {r : α → α → Prop} {a b : α} (h : r a b) : Star r a b :=
  .step a b b h (.refl b)

theorem Star.trans {α : Type} {r : α → α → Prop} {a b c : α}
    (h₁ : Star r a b) (h₂ : Star r b c) : Star r a c := by
  induction h₁ with
  | refl => exact h₂
  | step a b _ hab _ ih => exact .step a b c hab (ih h₂)
```

## The machine

The machine has a program counter and a balance. Each instruction does one
thing. `jlt` jumps when the balance is below a limit, and that's the only way
the machine makes a decision:

```lean
inductive BInstr where
  | dep (n : Nat)
  | wd (n : Nat)
  | jlt (limit : Nat) (k : Int)   -- jump by `k` if the balance is below `limit`
  | jmp (k : Int)
  deriving Repr

structure BState where
  pc : Int
  bal : Nat

inductive BResult where
  | next (s : BState)
  | overdrawn
  | stuck

def exec1 (i : BInstr) (s : BState) : BResult :=
  match i with
  | .dep n => .next ⟨s.pc + 1, s.bal + n⟩
  | .wd n => if n ≤ s.bal then .next ⟨s.pc + 1, s.bal - n⟩ else .overdrawn
  | .jlt l k => if s.bal < l then .next ⟨s.pc + 1 + k, s.bal⟩ else .next ⟨s.pc + 1, s.bal⟩
  | .jmp k => .next ⟨s.pc + 1 + k, s.bal⟩

def bstep (code : List BInstr) (s : BState) : BResult :=
  if s.pc < 0 then .stuck else
  match code[s.pc.toNat]? with
  | some i => exec1 i s
  | none => .stuck

def BStep (code : List BInstr) (s s' : BState) : Prop := bstep code s = .next s'
```

`exec1` says what an instruction does wherever it is, and `bstep` finds the
instruction at `pc`. The machine **halts** when `pc` reaches the end of the
code; at that point `bstep` is `stuck`, because there's no instruction there.
A jump that lands outside the code also gets stuck. Correct compiled code
must never do that, and the theorem below rules it out.

## The compiler

Commands with no control flow compile to one instruction each. `seq` is
concatenation. Control flow becomes jumps, with offsets computed from the
lengths of the compiled parts:

```lean
def comp : Cmd → List BInstr
  | .skip => []
  | .deposit n => [.dep n]
  | .withdraw n => [.wd n]
  | .seq c₁ c₂ => comp c₁ ++ comp c₂
  | .ifAtLeast l c₁ c₂ =>
    [.jlt l ((comp c₁).length + 1)] ++ comp c₁ ++ [.jmp (comp c₂).length] ++ comp c₂
  | .whileAtLeast l c =>
    [.jlt l ((comp c).length + 1)] ++ comp c ++ [.jmp (-((comp c).length + 2 : Int))]

#eval comp (.whileAtLeast 100 (.withdraw 100))
-- [BInstr.jlt 100 2, BInstr.wd 100, BInstr.jmp (-3)]
```

- `ifAtLeast l c₁ c₂`: if the balance is below `l`, jump over `c₁` and the
  `jmp` that follows it, landing at the start of `c₂`. Otherwise fall into
  `c₁`, and at its end jump over `c₂`.
- `whileAtLeast l c`: test, run the body, jump back to the test. The backward
  jump's offset is negative, which is why offsets are `Int`s.

Running the machine with fuel, as in Lecture 7:

```lean
def bfuel (code : List BInstr) : Nat → BState → Option Result
  | 0, _ => none
  | n + 1, s =>
    if s.pc = code.length then some (.ok s.bal) else
    match bstep code s with
    | .next s' => bfuel code n s'
    | .overdrawn => some .overdrawn
    | .stuck => none

#eval bfuel (comp (.whileAtLeast 100 (.withdraw 100))) 100 ⟨0, 250⟩   -- some (Result.ok 50)
```

## Code at an offset

The statement of correctness has to talk about code that sits somewhere in
the middle of a bigger program, because `seq` puts `comp c₂` after
`comp c₁`, and the loop's body sits after the test. `CodeAt code pc c` says
`c` appears in `code` starting at position `pc`:

```lean
def CodeAt (code : List BInstr) (pc : Int) (c : List BInstr) : Prop :=
  ∃ pre post, code = pre ++ c ++ post ∧ (pre.length : Int) = pc

theorem CodeAt.left {code : List BInstr} {pc : Int} {a b : List BInstr}
    (h : CodeAt code pc (a ++ b)) : CodeAt code pc a := by
  obtain ⟨pre, post, rfl, hpc⟩ := h
  exact ⟨pre, b ++ post, by simp, hpc⟩

theorem CodeAt.right {code : List BInstr} {pc : Int} {a b : List BInstr}
    (h : CodeAt code pc (a ++ b)) : CodeAt code (pc + a.length) b := by
  obtain ⟨pre, post, rfl, hpc⟩ := h
  exact ⟨pre ++ a, post, by simp, by simp; omega⟩

theorem CodeAt.cast {code : List BInstr} {pc pc' : Int} {c : List BInstr}
    (h : CodeAt code pc c) (e : pc = pc') : CodeAt code pc' c := e ▸ h
```

Splitting `a ++ b` gives `a` at `pc` and `b` at `pc + a.length`. Most of the
proof's arithmetic is checking that two ways of writing a `pc` agree, which
`omega` does: `cast` takes an equation between them.

The one fact about running code: at an offset holding instruction `i`,
`bstep` does what `i` does. Then `step_at` packages one step, and `star_eq`
lets the final state be written in whatever form the goal uses:

```lean
theorem CodeAt.bstep_eq {code : List BInstr} {pc : Int} {i : BInstr} {bal : Nat}
    (h : CodeAt code pc [i]) : bstep code ⟨pc, bal⟩ = exec1 i ⟨pc, bal⟩ := by
  obtain ⟨pre, post, rfl, rfl⟩ := h
  simp [bstep]; intro h; omega

theorem step_at {code : List BInstr} {p pc : Int} {i : BInstr} {bal : Nat} {s' : BState}
    (hc : CodeAt code p [i]) (hp : p = pc) (he : exec1 i ⟨pc, bal⟩ = .next s') :
    BStep code ⟨pc, bal⟩ s' := by
  subst hp; show bstep _ _ = _; rw [hc.bstep_eq]; exact he

theorem star_eq {code : List BInstr} {s s₁ s₂ : BState}
    (h : Star (BStep code) s s₁) (e : s₁ = s₂) : Star (BStep code) s s₂ := e ▸ h
```

## Correctness

The theorem is a **forward simulation**: each source run is matched by a
machine run. Every finishing run of `c` from balance `b` takes the machine
from the start of `comp c` to its end, with the same final balance. It's
stated for code at any offset, so the induction hypotheses apply to the
parts:

```lean
theorem comp_ok {code : List BInstr} {c : Cmd} {b b' : Nat} (h : Runs c b (.ok b')) :
    ∀ {pc : Int}, CodeAt code pc (comp c) →
      Star (BStep code) ⟨pc, b⟩ ⟨pc + (comp c).length, b'⟩ := by
  generalize hr : Result.ok b' = r at h
  induction h generalizing b' with
  | skip => cases hr; intro pc _; exact star_eq (.refl _) (by simp [comp])
  | deposit n b =>
    cases hr; intro pc hc
    simp only [comp] at hc ⊢
    exact star_eq (.single (step_at (s' := ⟨pc + 1, b + n⟩) hc rfl (by simp [exec1]))) (by simp)
  | withdraw_ok n b hn =>
    cases hr; intro pc hc
    simp only [comp] at hc ⊢
    exact star_eq (.single (step_at (s' := ⟨pc + 1, b - n⟩) hc rfl (by simp [exec1, hn]))) (by simp)
  | withdraw_fail => cases hr
  | seq_ok c₁ c₂ b b₁ r _ _ ih₁ ih₂ =>
    intro pc hc
    simp only [comp] at hc ⊢
    exact (ih₁ rfl hc.left).trans (star_eq (ih₂ hr hc.right) (by simp; omega))
  | seq_fail => cases hr
  | if_yes l c₁ c₂ b r hl _ ih =>
    intro pc hc
    simp only [comp] at hc ⊢
    have hj := hc.left.left.left
    have h₁ := hc.left.left.right
    have hjmp := hc.left.right
    simp only [List.length_append, List.length_cons, List.length_nil] at h₁ hjmp ⊢
    refine .step _ ⟨pc + 1, b⟩ _ (step_at hj rfl (by simp [exec1]; omega)) ?_
    refine (ih hr (h₁.cast (by omega))).trans (star_eq (.single (step_at
      (s' := ⟨pc + 1 + (comp c₁).length + 1 + (comp c₂).length, b'⟩) hjmp (by omega)
      (by simp [exec1]))) ?_)
    simp; omega
  | if_no l c₁ c₂ b r hl _ ih =>
    intro pc hc
    simp only [comp] at hc ⊢
    have hj := hc.left.left.left
    have h₂ := hc.right
    simp only [List.length_append, List.length_cons, List.length_nil] at h₂ ⊢
    refine .step _ ⟨pc + 1 + ((comp c₁).length + 1), b⟩ _ (step_at hj rfl (by simp [exec1, hl])) ?_
    exact star_eq (ih hr (h₂.cast (by omega))) (by simp; omega)
  | while_no l c b hl =>
    cases hr; intro pc hc
    simp only [comp] at hc ⊢
    exact star_eq (.single (step_at (s' := ⟨pc + 1 + ((comp c).length + 1), b⟩) hc.left.left rfl
      (by simp [exec1, hl]))) (by simp; omega)
  | while_yes l c b b₁ r hl _ _ ih₁ ih₂ =>
    intro pc hc
    have hw := hc
    simp only [comp] at hc
    have hbody := hc.left.right
    have hjmp := hc.right
    simp only [List.length_append, List.length_cons, List.length_nil] at hbody hjmp
    refine .step _ ⟨pc + 1, b⟩ _ (step_at hc.left.left rfl (by simp [exec1]; omega)) ?_
    refine (ih₁ rfl (hbody.cast (by omega))).trans
      (.step _ ⟨pc, b₁⟩ _ (step_at hjmp (by omega) (by simp [exec1]; omega)) ?_)
    exact ih₂ hr hw
  | while_fail => cases hr

```

The proof is rule induction on the run, like every proof about `Runs` so
far. Each case lines up machine steps with the rule:

- `if_yes`: the `jlt` doesn't jump; run `c₁` (the induction hypothesis);
  then the `jmp` lands at the end.
- `if_no`: the `jlt` jumps to the start of `c₂`; run it.
- `while_yes`: test, run the body (`ih₁`), jump back to `pc`, and then the
  **rest of the loop** is a run of the same loop from the same `pc`, which
  is `ih₂`. The saved `hw` is the code fact for the whole loop again.

A failing run gets a second theorem of the same shape: the machine reaches
a state whose next step is `overdrawn`. Its `seq_ok` case uses `comp_ok` for
the first part, then the induction hypothesis for the second.

## Why this is enough

The theorem says nothing about the machine doing anything **else**: going
somewhere different, or failing when the source doesn't. It doesn't have
to. The machine is deterministic, `bstep` is a function, so from a given
state there's only one run. If that run passes through the state the theorem
names, no other run exists. So for a finishing source run, forward
simulation plus determinism gives the converse direction too.

That's how CompCert, the verified C compiler, is structured: forward
simulations for each pass, and determinism of the target to turn them
around.

What it doesn't give you is anything about runs that **don't** finish. A
source program that loops forever has no `Runs` derivation, so the theorem
says nothing about what its compiled code does. Proving that the machine
loops forever too needs a different technique, which is the challenge
problem.

## Why Boa's theorem doesn't need types

The Boa compiler encodes booleans as `0` and `1` and doesn't check them at
run time: `jz` happily branches on `7`. You might expect compiler correctness
to need "the program is well-typed". For runs that end normally, it doesn't.
In Boa's semantics, every operation checks the kinds of its values, and any
mismatch is a `typeError`. So a run that ends normally passed every check,
and every value the compiled code sees is a proper encoding.

Runs that end in an error are different. `if 7 then …` is a `typeError` in
Boa, but the compiled code just takes the branch. So the error theorem
assumes the error isn't a `typeError`. Unit 7's `bigStep_typed` supplies
that for well-typed programs.

## Reading

- *Concrete Semantics*, chapter 8 (compiling IMP to a stack machine).
- Xavier Leroy, *Mechanized Semantics* lectures (Collège de France),
  compilation and simulation.
- Xavier Leroy, "Formal verification of a realistic compiler",
  *Communications of the ACM*, 2009.
