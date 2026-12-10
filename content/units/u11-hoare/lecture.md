# Lecture 11: Hoare logic

So far the theorems have been about **all** programs: every well-typed
program avoids `typeError`, every program compiles correctly. Now the
question is about **one** program: does it do what it's supposed to? A
**Hoare triple** `{P} c {Q}` says: started in a state satisfying the
precondition `P`, the command `c` doesn't fail, and if it finishes, the final
state satisfies the postcondition `Q`.

The examples use the bank-account language from Lecture 7.

## Triples, defined by the semantics

An **assertion** is a property of states. Here a state is a balance, so an
assertion is a Lean predicate on `Nat`. Writing assertions as Lean
predicates, instead of as formulas in some syntax of our own, is called a
**shallow embedding**: Lean's whole logic is available inside assertions,
for free.

A triple is then **defined** in terms of the big-step semantics:

```lean
abbrev Assn := Nat → Prop

def Triple (P : Assn) (c : Cmd) (Q : Assn) : Prop :=
  ∀ b r, P b → Runs c b r → ∃ b', r = .ok b' ∧ Q b'
```

Two things to notice:

- **No errors.** Every run from a state satisfying `P` must end `ok`. A
  command that might overdraw doesn't satisfy any triple whose precondition
  allows it.
- **Partial correctness.** A run that never ends has no result, so it
  satisfies the triple vacuously. `{True} whileAtLeast 0 skip {False}`
  holds. Proving termination is a separate job.

## The rules are theorems

In a textbook, Hoare logic is a set of inference rules. Here each rule is a
**theorem** about `Triple`, proved from the semantics. That's what makes them
trustworthy: a wrong rule would fail to prove.

```lean
theorem triple_skip (Q : Assn) : Triple Q .skip Q := by
  intro b r hq h; cases h; exact ⟨b, rfl, hq⟩

theorem triple_deposit (n : Nat) (Q : Assn) : Triple (fun b => Q (b + n)) (.deposit n) Q := by
  intro b r hq h; cases h; exact ⟨_, rfl, hq⟩

theorem triple_withdraw (n : Nat) (Q : Assn) :
    Triple (fun b => n ≤ b ∧ Q (b - n)) (.withdraw n) Q := by
  intro b r ⟨hn, hq⟩ h
  cases h with
  | withdraw_ok => exact ⟨_, rfl, hq⟩
  | withdraw_fail _ _ h => omega
```

The `withdraw` rule's precondition includes `n ≤ b`, which is the condition
for the withdrawal not to fail. This is the shape of every rule for a
command that can fail: its precondition says it doesn't.

The assignment-like rules are **backwards**: the precondition is the
postcondition, evaluated at the state the command produces. For Boa's
`x := e`, that's

```
{fun σ => ∃ v, eval σ e = .ok v ∧ Q (update σ x v)} x := e {Q}
```

The textbook rule is `{Q[x := e]} x := e {Q}`, which substitutes `e` for
`x` inside the formula `Q`. That needs `Q` to be syntax. With a shallow
embedding, `Q` is a Lean function, and "`Q` at the updated store" does the
same job. Unit 3's substitution lemma is exactly the statement that the two
agree. The Boa rule also has to say that `e` evaluates without an error.

Sequencing chains two triples through a middle assertion:

```lean
theorem triple_seq (A B C : Assn) (c₁ c₂ : Cmd) (h₁ : Triple A c₁ B) (h₂ : Triple B c₂ C) :
    Triple A (.seq c₁ c₂) C := by
  intro b r ha h
  cases h with
  | seq_ok _ _ _ b₁ _ hc₁ hc₂ =>
    obtain ⟨_, he, hb⟩ := h₁ b _ ha hc₁
    cases he
    exact h₂ b₁ r hb hc₂
  | seq_fail _ _ _ hc₁ =>
    obtain ⟨_, he, _⟩ := h₁ b _ ha hc₁
    cases he
```

## Loops and invariants

A loop rule can't follow the loop's iterations one by one, because there
might be any number of them. Instead it uses an **invariant**: an assertion
`I` that the body preserves whenever the loop condition holds. Then `I` holds
whenever the loop is tested, and when the loop exits, `I` holds together with
the negated condition:

```lean
theorem triple_while (I : Assn) (l : Nat) (c : Cmd)
    (hc : Triple (fun b => I b ∧ l ≤ b) c I) :
    Triple I (.whileAtLeast l c) (fun b => I b ∧ b < l) := by
  intro b r hi h
  generalize hw : Cmd.whileAtLeast l c = w at h
  induction h with
  | while_no _ _ _ hl => cases hw; exact ⟨_, rfl, hi, hl⟩
  | while_yes _ _ b b₁ _ hl hbody _ _ ih₂ =>
    cases hw
    obtain ⟨_, he, hi'⟩ := hc b _ ⟨hi, hl⟩ hbody
    cases he
    exact ih₂ hi' rfl
  | while_fail _ _ b hl hbody =>
    cases hw
    obtain ⟨_, he, _⟩ := hc b _ ⟨hi, hl⟩ hbody
    cases he
  | _ => cases hw
```

The proof is rule induction on the run, like `Runs.round` in Lecture 7: an
invariant is a property that every iteration preserves. Here it's chosen per
loop, by whoever is proving the program correct.

## Consequence

The rules produce triples with particular pre- and postconditions. The rule
of **consequence** lets you strengthen the precondition and weaken the
postcondition, so that the triple you need follows from the one a rule gave
you:

```lean
theorem triple_consequence (A A' B B' : Assn) (c : Cmd) (h : Triple A c B)
    (hA : ∀ b, A' b → A b) (hB : ∀ b, B b → B' b) : Triple A' c B' := by
  intro b r ha hc
  obtain ⟨b', he, hb⟩ := h b r (hA b ha) hc
  exact ⟨b', he, hB b' hb⟩
```

## A proof

`drain` withdraws 100 at a time while the balance is at least 100. It leaves
the remainder modulo 100:

```lean
def drain : Cmd := .whileAtLeast 100 (.withdraw 100)

theorem drain_correct (k : Nat) :
    Triple (fun b => b % 100 = k) drain (fun b => b = k) := by
  refine triple_consequence _ _ _ _ _ (triple_while (fun b => b % 100 = k) 100 _ ?_)
    (fun _ h => h) ?_
  · refine triple_consequence _ _ _ _ _ (triple_withdraw 100 (fun b => b % 100 = k)) ?_ (fun _ h => h)
    intro b ⟨hk, hl⟩
    exact ⟨hl, by omega⟩
  · intro b ⟨hk, hl⟩
    omega

```

The invariant is "the balance modulo 100 is `k`". The body preserves it,
because `withdraw 100` doesn't change the remainder, and it can't fail,
because the loop condition says the balance is at least 100. On exit, the
balance is below 100 with remainder `k`, so it is `k`.

Most of the work in a proof like this is choosing the invariant and checking
the implications that consequence asks for. Those implications are plain
facts about numbers, and `omega` proves them. The next unit automates
everything else.

## Reading

- *Software Foundations*, vol. 2, "Hoare" and "Hoare2".
- *Concrete Semantics*, chapter 12.
- *The Hitchhiker's Guide to Logical Verification*, "Hoare Logic".
