# Lecture 9: Small-step semantics

Big-step semantics jumps from a statement straight to its outcome. It says
nothing about what happens along the way, and nothing at all about a run that
never ends: no outcome means no derivation. **Small-step** semantics describes
one step of computation at a time. A run is a sequence of steps, and a run
that never ends is an infinite sequence, which is something you can talk
about.

This unit is all study. The tool keeps using big-step semantics and the fuel
interpreter. But small steps are how the machine in Unit 10 works, and they
give type soundness its textbook form, progress and preservation.

The examples use the bank-account language from Lecture 7.

## Configurations and steps

A **configuration** is a snapshot of a run: either a command still to run
with the current balance, or a finished result.

```lean
inductive Conf where
  | run (c : Cmd) (b : Nat)
  | done (r : Result)
```

Each rule does one small piece of work. A `seq` steps its first part (by
`seq_step`), and when that finishes, the sequence becomes its second part. A
loop **unfolds** into an `if` containing the body followed by the loop
again, so there's no separate rule for each kind of iteration:

```lean
inductive Step : Conf → Conf → Prop where
  | skip (b : Nat) : Step (.run .skip b) (.done (.ok b))
  | deposit (n b : Nat) : Step (.run (.deposit n) b) (.done (.ok (b + n)))
  | withdraw_ok (n b : Nat) : n ≤ b → Step (.run (.withdraw n) b) (.done (.ok (b - n)))
  | withdraw_fail (n b : Nat) : b < n → Step (.run (.withdraw n) b) (.done .overdrawn)
  | seq_step (c₁ c₁' c₂ : Cmd) (b b' : Nat) :
      Step (.run c₁ b) (.run c₁' b') → Step (.run (.seq c₁ c₂) b) (.run (.seq c₁' c₂) b')
  | seq_ok (c₁ c₂ : Cmd) (b b' : Nat) :
      Step (.run c₁ b) (.done (.ok b')) → Step (.run (.seq c₁ c₂) b) (.run c₂ b')
  | seq_fail (c₁ c₂ : Cmd) (b : Nat) :
      Step (.run c₁ b) (.done .overdrawn) → Step (.run (.seq c₁ c₂) b) (.done .overdrawn)
  | if_yes (l : Nat) (c₁ c₂ : Cmd) (b : Nat) : l ≤ b → Step (.run (.ifAtLeast l c₁ c₂) b) (.run c₁ b)
  | if_no (l : Nat) (c₁ c₂ : Cmd) (b : Nat) : b < l → Step (.run (.ifAtLeast l c₁ c₂) b) (.run c₂ b)
  | loop (l : Nat) (c : Cmd) (b : Nat) :
      Step (.run (.whileAtLeast l c) b)
        (.run (.ifAtLeast l (.seq c (.whileAtLeast l c)) .skip) b)
```

A whole run is the reflexive–transitive closure: zero or more steps. Lean's
core library doesn't have it, so we define it, for any relation:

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

A run of `drain` from 150, one step at a time:

```lean
-- withdraw 100 at a time while there's at least 100
def drain : Cmd := .whileAtLeast 100 (.withdraw 100)

example : Star Step (.run drain 150) (.done (.ok 50)) :=
  .step _ _ _ (.loop 100 _ 150) <|
  .step _ _ _ (.if_yes 100 _ _ 150 (by decide)) <|
  .step _ _ _ (.seq_ok _ _ 150 50 (.withdraw_ok 100 150 (by decide))) <|
  .step _ _ _ (.loop 100 _ 50) <|
  .step _ _ _ (.if_no 100 _ _ 50 (by decide)) <|
  .single (.skip 50)
```

## Determinism

`Step` is deterministic: each configuration has at most one next one. The
proof is rule induction on one step and inversion on the other, as for
big-step. The `seq` rules are the interesting cases, because all three need a
step of the first part, and the induction hypothesis says those steps agree.

## Big-step and small-step agree

**Big to small.** Each big-step rule becomes a sequence of small steps. The
`seq` rules need a way to run `c₁`'s steps **inside** `seq c₁ c₂`. `seqConf`
says where each configuration of `c₁` ends up, and a step of `c₁` becomes
exactly one step of the sequence:

```lean
def seqConf (c₂ : Cmd) : Conf → Conf
  | .run c b => .run (.seq c c₂) b
  | .done (.ok b) => .run c₂ b
  | .done .overdrawn => .done .overdrawn

theorem Step.seq_lift {c₁ : Cmd} {b : Nat} {k : Conf} (c₂ : Cmd)
    (h : Step (.run c₁ b) k) : Step (.run (.seq c₁ c₂) b) (seqConf c₂ k) := by
  match k, h with
  | .run _ _, h => exact .seq_step _ _ _ _ _ h
  | .done (.ok _), h => exact .seq_ok _ _ _ _ h
  | .done .overdrawn, h => exact .seq_fail _ _ _ h

theorem star_seq_lift {c₁ : Cmd} {b : Nat} {k : Conf} (c₂ : Cmd)
    (h : Star Step (.run c₁ b) k) : Star Step (.run (.seq c₁ c₂) b) (seqConf c₂ k) := by
  generalize hk : Conf.run c₁ b = k₀ at h
  induction h generalizing c₁ b with
  | refl => subst hk; exact .refl _
  | step _ k' _ hab hrest ih =>
    subst hk
    match k', hab, hrest with
    | .run _ _, hab, _ => exact .step _ _ _ (hab.seq_lift c₂) (ih rfl)
    | .done _, hab, .refl _ => exact .single (hab.seq_lift c₂)
    | .done _, _, .step _ _ _ h _ => cases h
```

The `match` in `star_seq_lift` handles the last step of `c₁`'s run: once it
reaches `done`, nothing can follow (`done` has no steps), so the remaining
`Star` must be `refl`.

Then each big-step rule is a few small steps, glued with `trans`:

```lean
theorem runs_star {c : Cmd} {b : Nat} {r : Result} (h : Runs c b r) :
    Star Step (.run c b) (.done r) := by
  induction h with
  | skip => exact .single (.skip _)
  | deposit => exact .single (.deposit _ _)
  | withdraw_ok _ _ h => exact .single (.withdraw_ok _ _ h)
  | withdraw_fail _ _ h => exact .single (.withdraw_fail _ _ h)
  | seq_ok c₁ c₂ _ _ _ _ _ ih₁ ih₂ => exact (star_seq_lift c₂ ih₁).trans ih₂
  | seq_fail c₁ c₂ _ _ ih => exact star_seq_lift c₂ ih
  | if_yes _ _ _ _ _ h _ ih => exact .step _ _ _ (.if_yes _ _ _ _ h) ih
  | if_no _ _ _ _ _ h _ ih => exact .step _ _ _ (.if_no _ _ _ _ h) ih
  | while_no l c b h =>
    exact .step _ _ _ (.loop _ _ _) (.step _ _ _ (.if_no _ _ _ _ h) (.single (.skip _)))
  | while_yes l c _ _ _ h _ _ ih₁ ih₂ =>
    exact .step _ _ _ (.loop _ _ _) (.step _ _ _ (.if_yes _ _ _ _ h)
      ((star_seq_lift (.whileAtLeast l c) ih₁).trans ih₂))
  | while_fail l c _ h _ ih =>
    exact .step _ _ _ (.loop _ _ _) (.step _ _ _ (.if_yes _ _ _ _ h)
      (star_seq_lift (.whileAtLeast l c) ih))
```

**Small to big.** The key lemma: if `k` steps to `k'`, and `k'` finishes
with `r`, then so does `k`. "Finishes" means a big-step derivation for a
`run` configuration, and equality for a `done` one:

```lean
def Ends : Conf → Result → Prop
  | .run c b, r => Runs c b r
  | .done r', r => r' = r

theorem step_ends {k k' : Conf} {r : Result} (h : Step k k') (h' : Ends k' r) : Ends k r := by
  induction h generalizing r with
  | skip | deposit => cases h'; constructor
  | withdraw_ok _ _ hn => cases h'; exact .withdraw_ok _ _ hn
  | withdraw_fail _ _ hn => cases h'; exact .withdraw_fail _ _ hn
  | seq_step _ _ _ _ _ _ ih =>
    cases h' with
    | seq_ok _ _ _ b'' _ h₁ h₂ => exact .seq_ok _ _ _ b'' _ (ih h₁) h₂
    | seq_fail _ _ _ h₁ => exact .seq_fail _ _ _ (ih h₁)
  | seq_ok _ _ _ _ _ ih => exact .seq_ok _ _ _ _ _ (ih rfl) h'
  | seq_fail _ _ _ _ ih => cases h'; exact .seq_fail _ _ _ (ih rfl)
  | if_yes _ _ _ _ hl => exact .if_yes _ _ _ _ _ hl h'
  | if_no _ _ _ _ hl => exact .if_no _ _ _ _ _ hl h'
  | loop l c b =>
    show Runs _ _ _
    cases h' with
    | if_yes _ _ _ _ _ hl hs =>
      cases hs with
      | seq_ok _ _ _ b' _ h₁ h₂ => exact .while_yes _ _ _ b' _ hl h₁ h₂
      | seq_fail _ _ _ h₁ => exact .while_fail _ _ _ hl h₁
    | if_no _ _ _ _ _ hl hs => cases hs; exact .while_no _ _ _ hl
```

Then induct on the `Star`:

```lean
theorem star_runs {c : Cmd} {b : Nat} {r : Result}
    (h : Star Step (.run c b) (.done r)) : Runs c b r := by
  have key : ∀ k k', Star Step k k' → ∀ r, k' = .done r → Ends k r := by
    intro k k' h
    induction h with
    | refl => intro r h; subst h; rfl
    | step _ _ _ hab _ ih => intro r h; exact step_ends hab (ih r h)
  exact key _ _ h r rfl
```

So the two semantics define the same outcomes: `Runs c b r` holds exactly when
`Star Step (.run c b) (.done r)`.

## Divergence

In small steps, "runs forever" is a positive statement: every configuration
the run can reach can take another step. For `whileAtLeast 0 skip`, the
reachable configurations are three particular ones. The proof shows that set
is closed under steps, and that each of its members can step:

```lean
theorem spin_small (b : Nat) (k : Conf) (h : Star Step (.run (.whileAtLeast 0 .skip) b) k) :
    ∃ k', Step k k' := by
  have reach : ∀ k k', Star Step k k' →
      (k = .run (.whileAtLeast 0 .skip) b ∨
        k = .run (.ifAtLeast 0 (.seq .skip (.whileAtLeast 0 .skip)) .skip) b ∨
        k = .run (.seq .skip (.whileAtLeast 0 .skip)) b) →
      (k' = .run (.whileAtLeast 0 .skip) b ∨
        k' = .run (.ifAtLeast 0 (.seq .skip (.whileAtLeast 0 .skip)) .skip) b ∨
        k' = .run (.seq .skip (.whileAtLeast 0 .skip)) b) := by
    intro k k' h
    induction h with
    | refl => exact id
    | step _ _ _ hab _ ih =>
      intro hk
      apply ih
      rcases hk with rfl | rfl | rfl
      · cases hab; exact .inr (.inl rfl)
      · cases hab with
        | if_yes => exact .inr (.inr rfl)
        | if_no _ _ _ _ h => omega
      · cases hab with
        | seq_step _ _ _ _ _ h => cases h
        | seq_ok _ _ _ _ h => cases h; exact .inl rfl
        | seq_fail _ _ _ h => cases h
  rcases reach _ _ h (.inl rfl) with rfl | rfl | rfl
  · exact ⟨_, .loop _ _ _⟩
  · exact ⟨_, .if_yes _ _ _ _ (Nat.zero_le b)⟩
  · exact ⟨_, .seq_ok _ _ _ _ (.skip _)⟩
```

## Progress and preservation

Type soundness in small-step style has two halves:

- **Progress:** a well-typed configuration that isn't finished can take a
  step.
- **Preservation:** a step from a well-typed configuration gives a well-typed
  configuration.

Together: a run of a well-typed program never reaches a configuration that's
unfinished and stuck, and never reaches a bad final one.

In this language, progress holds for every command, typed or not, because
every situation has a rule:

```lean
theorem progress (c : Cmd) (b : Nat) : ∃ k, Step (.run c b) k := by
  induction c generalizing b with
  | skip => exact ⟨_, .skip b⟩
  | deposit n => exact ⟨_, .deposit n b⟩
  | withdraw n =>
    by_cases h : n ≤ b
    · exact ⟨_, .withdraw_ok n b h⟩
    · exact ⟨_, .withdraw_fail n b (by omega)⟩
  | seq c₁ c₂ ih₁ _ =>
    obtain ⟨k, hk⟩ := ih₁ b
    exact ⟨_, hk.seq_lift c₂⟩
  | ifAtLeast l c₁ c₂ =>
    by_cases h : l ≤ b
    · exact ⟨_, .if_yes l c₁ c₂ b h⟩
    · exact ⟨_, .if_no l c₁ c₂ b (by omega)⟩
  | whileAtLeast l c => exact ⟨_, .loop l c b⟩
```

Boa is the same: there are rules for conditions that turn out to be
integers, which step to a `typeError`. So in Boa, the work is all in
preservation, and that's where "never a `typeError`" goes: a final
configuration that's a type error is simply not well-typed.

Here's preservation for the multiple-of-10 property from Lectures 6 and 7.
An overdrawn result counts as fine, which plays the role of "any error except
a type error":

```lean
inductive Round : Cmd → Prop where
  | skip : Round .skip
  | deposit (n : Nat) : n % 10 = 0 → Round (.deposit n)
  | withdraw (n : Nat) : n % 10 = 0 → Round (.withdraw n)
  | seq (c₁ c₂ : Cmd) : Round c₁ → Round c₂ → Round (.seq c₁ c₂)
  | ifAtLeast (l : Nat) (c₁ c₂ : Cmd) : Round c₁ → Round c₂ → Round (.ifAtLeast l c₁ c₂)
  | whileAtLeast (l : Nat) (c : Cmd) : Round c → Round (.whileAtLeast l c)

def ConfOk : Conf → Prop
  | .run c b => Round c ∧ b % 10 = 0
  | .done (.ok b) => b % 10 = 0
  | .done .overdrawn => True

theorem preservation {k k' : Conf} (h : Step k k') (hk : ConfOk k) : ConfOk k' := by
  induction h with
  | skip => exact hk.2
  | deposit n b =>
    obtain ⟨hc, hb⟩ := hk
    cases hc with
    | deposit _ hn => show (b + n) % 10 = 0; omega
  | withdraw_ok n b _ =>
    obtain ⟨hc, hb⟩ := hk
    cases hc with
    | withdraw _ hn => show (b - n) % 10 = 0; omega
  | withdraw_fail => trivial
  | seq_step _ _ _ _ _ _ ih =>
    obtain ⟨hc, hb⟩ := hk
    cases hc with
    | seq _ _ h₁ h₂ => exact ⟨.seq _ _ (ih ⟨h₁, hb⟩).1 h₂, (ih ⟨h₁, hb⟩).2⟩
  | seq_ok _ _ _ _ _ ih =>
    obtain ⟨hc, hb⟩ := hk
    cases hc with
    | seq _ _ h₁ h₂ => exact ⟨h₂, ih ⟨h₁, hb⟩⟩
  | seq_fail => trivial
  | if_yes =>
    obtain ⟨hc, hb⟩ := hk
    cases hc with
    | ifAtLeast _ _ _ h₁ _ => exact ⟨h₁, hb⟩
  | if_no =>
    obtain ⟨hc, hb⟩ := hk
    cases hc with
    | ifAtLeast _ _ _ _ h₂ => exact ⟨h₂, hb⟩
  | loop =>
    obtain ⟨hc, hb⟩ := hk
    have hw := hc
    cases hc with
    | whileAtLeast _ _ h => exact ⟨.ifAtLeast _ _ _ (.seq _ _ h hw) .skip, hb⟩

```

The `loop` case shows the unfolded loop is well-typed. Its body is, and it
contains the whole loop again, which is the `hw` we saved before `cases`.

## Reading

- *Software Foundations*, vol. 2, "Smallstep".
- *Concrete Semantics*, §7.3 (small-step semantics and its equivalence with
  big-step).
