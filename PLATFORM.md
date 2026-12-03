# How the course site works

This repository is the **course**: the syllabus, lectures, assignments and
autograders, plus a small website that runs on your machine. It contains no
solutions.

Your **project** is a separate Lean repository, anywhere outside this one,
that you build up over the whole course. You submit homework by submitting a
snapshot of that project.

## Running the site

```
uv run python -m course        # then open http://127.0.0.1:5050/
```

Set `PORT=...` to use a different port.

## Layout

```
SYLLABUS.md, LANGUAGE.md, PLATFORM.md
content/units/<unit>/
  unit.toml        title
  lecture.md       short notes; examples avoid solving the homework
  assignment.md    problems and the required interface
  grader/P*.lean   one Lean file per problem
course/            the site (Flask) and the grader
state/             git-ignored: settings.json and submissions/
```

## Your project

- It is a Lake project with a library whose root module is `Boa`. Every
  grader starts with `import Boa`.
- It provides the names and theorem statements listed in each assignment's
  **required interface**. Everything else (file layout, helper lemmas, proof
  style) is up to you.
- It evolves. When a later unit changes a definition, you update your earlier
  proofs. Each grader checks only the snapshot submitted for its own unit.

## Submitting and grading

**Submit HEAD** on an assignment page does the following:

1. Copies your project's latest commit (`git archive HEAD`) into
   `state/submissions/<unit>/<NNN>/src`. Uncommitted changes are not included;
   the site lists them as a warning.
2. Runs `lake build` in the snapshot.
3. For each problem file, runs `lake env lean P*.lean` inside the snapshot.

A problem passes if Lean accepts its file and no proof it checks depends on
`sorryAx`. Problem files contain three kinds of check:

- **Statement checks,** such as
  `theorem check : ∀ xs, rev (rev xs) = xs := @rev_rev`. These pass only if
  your theorem has exactly the stated type.
- **Behaviour tests,** such as `example : rev [1, 2, 3] = [3, 2, 1] := rfl`.
- **`#print axioms`** on each statement check, which is how a `sorry` gets
  detected.

Grading is pass/fail. You can resubmit as often as you like. **Regrade**
re-runs the current grader on an old snapshot, which is useful if a grader gets
fixed.

## Feedback

Any `feedback.md` placed in a submission's folder appears on its submission
page. If you're taking the course with an AI assistant as instructor (for
example Claude Code), ask it to review a submission and write that file.
