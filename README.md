# Verified Language Implementation in Lean 4

A self-paced, college-style course: build a small language (Boa) in Lean and
prove its interpreter, type checker, compiler and verifier correct.

- [SYLLABUS.md](SYLLABUS.md): units, topics and readings
- [LANGUAGE.md](LANGUAGE.md): the Boa language specification
- [PLATFORM.md](PLATFORM.md): how the local course site, submissions and grading work

## Start

You need `git` and [uv](https://docs.astral.sh/uv/getting-started/installation/)
(a Python project manager, which also fetches a suitable Python for you). Lean
is installed as part of Unit 0. Then, from this directory:

```
uv run python -m course         # open http://127.0.0.1:5050/
```

Then open Unit 0. Your settings and submissions are kept in `state/`, which
git ignores.
