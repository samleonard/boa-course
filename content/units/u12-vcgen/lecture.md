# Lecture 12: Verification-condition generation

Last unit's proofs had a pattern. Choose an assertion between each pair of
statements, apply a rule, and check an implication with `omega` or `grind`.
Almost all of that is mechanical. The one creative step is the loop
invariant, and Boa programs already carry invariants in their source.

This unit automates the rest. A **verification-condition generator**
computes, from an annotated program, a Lean proposition (the **VCs**) such
that proving it proves the program correct. Then a tactic proves the VCs.
This is how Dafny, Why3, Frama-C and similar tools work.

## Weakest preconditions

Given a command and a postcondition `Q`, the **weakest precondition** is the
assertion that holds of exactly the starting states from which the command
succeeds and ends in `Q`. Each case is the matching Hoare rule, read
backwards. For the bank language, without loops for now:

```lean
def wpc : Cmd → (Nat → Prop) → (Nat → Prop)
  | .skip, Q => Q
  | .deposit n, Q => fun b => Q (b + n)
  | .withdraw n, Q => fun b => n ≤ b ∧ Q (b - n)
  | .seq c₁ c₂, Q => wpc c₁ (wpc c₂ Q)
  | .ifAtLeast l c₁ c₂, Q => fun b => (l ≤ b → wpc c₁ Q b) ∧ (b < l → wpc c₂ Q b)
  | .whileAtLeast _ _, _ => fun _ => False
```

Soundness is one rule induction, and it's the only theorem the generator
needs:

```lean
theorem wpc_sound {c : Cmd} {b : Nat} {r : Result} {Q : Nat → Prop}
    (h : Runs c b r) (hw : wpc c Q b) : ∃ b', r = .ok b' ∧ Q b' := by
  induction h generalizing Q with
  | skip => exact ⟨_, rfl, hw⟩
  | deposit => exact ⟨_, rfl, hw⟩
  | withdraw_ok => exact ⟨_, rfl, hw.2⟩
  | withdraw_fail _ _ hn => have := hw.1; omega
  | seq_ok _ _ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨_, he, hw₂⟩ := ih₁ hw
    cases he
    exact ih₂ hw₂
  | seq_fail _ _ _ _ ih =>
    obtain ⟨_, he, _⟩ := ih hw
    cases he
  | if_yes _ _ _ _ _ hl _ ih => exact ih (hw.1 hl)
  | if_no _ _ _ _ _ hl _ ih => exact ih (hw.2 hl)
  | while_no | while_yes | while_fail => exact hw.elim
```

`wpc` computes. Here it computes exactly which starting balances guarantee
at least 200 after `month`:

```lean
-- pay rent if you can, otherwise pay what you can
def month : Cmd := .seq (.deposit 1000) (.ifAtLeast 1500 (.withdraw 1500) (.withdraw 500))

example (b : Nat) : wpc month (fun b' => 200 ≤ b') b ↔ (b < 500 ∨ 700 ≤ b) := by
  simp [wpc, month]
  omega
```

The answer has a gap: a balance from 500 to 699 can pay the rent, and then
less than 200 is left. That's what a weakest precondition is for. And with
soundness, any balance it allows gives a successful run ending in the
postcondition:

```lean
example (b : Nat) (h : 700 ≤ b) : ∃ b', Runs month b (.ok b') ∧ 200 ≤ b' := by
  have hw : wpc month (fun b' => 200 ≤ b') b := by simp [wpc, month]; omega
  obtain ⟨b', hr⟩ : ∃ r, Runs month b r := by
    by_cases hb : 1500 ≤ b + 1000
    · exact ⟨_, .seq_ok _ _ _ _ _ (.deposit _ _) (.if_yes _ _ _ _ _ hb (.withdraw_ok _ _ hb))⟩
    · exact ⟨_, .seq_ok _ _ _ _ _ (.deposit _ _) (.if_no _ _ _ _ _ (by omega)
        (.withdraw_ok _ _ (by omega)))⟩
  obtain ⟨b'', he, hq⟩ := wpc_sound hr hw
  subst he
  exact ⟨b'', hr, hq⟩
```

## Loops

A loop's weakest precondition can't be computed this way, because it would
mean knowing what every number of iterations does. This is where the
annotation comes in. With an invariant `inv`, the generator takes `inv` as
the loop's precondition, and produces **side conditions** that justify it:

- From any state where `inv` holds and the condition is true, the body
  ends in `inv` again (the body's own `wp`, applied to `inv`).
- From any state where `inv` holds and the condition is false, the
  postcondition holds.

Boa's `wp` returns `inv` for a loop, and a separate function, `vc`, collects
the side conditions from every loop in the program. The VCs of a program are
"`vc` holds, and `requires` implies the `wp` of the body".

The side conditions are quantified over states: "**from any** state where
`inv` holds…". That's the same as last unit's `hoare_while`, which needed
the body triple for every state satisfying the invariant. It's also why the
invariant must be inductive, as discussed at the start of the course: the
side conditions are checked for states the program may never reach.

## Making the VCs provable automatically

The VCs are Lean propositions, so in principle any Lean proof works. The
goal is for one tactic, `simp` followed by `grind`, to prove the VCs of
typical programs. Three choices in the design make that possible.

**1. Quantify over integers, not over stores.** A side condition quantified
over every store `σ` talks about `σ "i"`, an unknown `Val` that could be an
`int` or a `bool`, and nothing can be said about it. Instead, the VCs
quantify over stores that **fit the declarations**: each declared variable
has its declared type, and every other name holds `int 0`. Written as
`fitsAll`, this unfolds by `simp` into one `∀ n : Int` (or `∀ b : Bool`) per
declared variable. After unfolding, `σ "i"` is a plain integer variable.

**2. Read conditions with `holds`, not by unfolding `eval`.** A condition
`a and b` evaluates by a `match` on the value of `a`. Unfolding that leaves
`match`es on unknown values, which neither `simp` nor `grind` gets through.
Instead, lemmas such as `holds σ (.and a b) ↔ holds σ a ∧ holds σ b` turn
Boa's connectives into Lean's `∧`, `∨` and `¬`, without opening `eval`'s
`and` and `or` cases. Only arithmetic and comparisons are unfolded, and those
become plain integer formulas.

**3. Check loops in `vc`, over all fitting stores.** Because side conditions
quantify over stores that fit, the soundness proof has to know that the
stores a program actually reaches fit too. That's type soundness, Unit 7's
`bigStep_typed`, plus the fact that well-typed programs only assign declared
variables. This is why VC-generator soundness assumes the program
type-checks.

What's left after `simp` is a formula over `Int`s and `Bool`s. `grind`
proves it, including steps that multiply variables, which `omega` can't do:

```lean
example (x y : Int) (h : 2 * x = y * (y + 1)) :
    2 * (x + (y + 1)) = (y + 1) * (y + 1 + 1) := by
  grind

example : ∀ q r y : Int, 0 < y → y ≤ r → (q + 1) * y + (r - y) = q * y + r := by
  grind

```

## What a failure means

If the tactic fails, there are four possibilities, and the tool can't tell
them apart:

- the program is wrong;
- the specification is wrong;
- an invariant is too weak to be inductive;
- the VC is true but beyond the automation, for example because it needs
  nonlinear facts `grind` doesn't find.

Soundness only goes one way. Proved VCs mean a correct program, but a correct
program can still have unprovable VCs, because of its annotations or because
of its arithmetic.

## Reading

- *Software Foundations*, vol. 2, "Hoare2" (decorated programs).
- *Concrete Semantics*, §12.2–12.4 (verification-condition generation and
  its soundness).
