"""Snapshot the student project and grade it.

Grading a submission:
  1. `lake build` in the snapshot.
  2. For each problem file `P*.lean` in the unit's grader directory, run
     `lake env lean <file>` inside the snapshot. A problem passes if Lean
     accepts the file and no `#print axioms` output mentions `sorryAx`.
"""

from __future__ import annotations

import io
import os
import shutil
import subprocess
import tarfile
import threading
import traceback
from pathlib import Path

from course import store

BUILD_TIMEOUT = 30 * 60
PROBLEM_TIMEOUT = 10 * 60

_grading_lock = threading.Lock()


class SubmitError(Exception):
    pass


def _git(project: Path, *args: str) -> str:
    result = subprocess.run(
        ["git", "-C", str(project), *args], capture_output=True, text=True
    )
    if result.returncode != 0:
        raise SubmitError(f"git {' '.join(args)} failed: {result.stderr.strip()}")
    return result.stdout


def snapshot(unit: store.Unit, project: Path) -> int:
    """Copy the project's HEAD commit into a new submission. Returns its number."""
    if not project.is_dir():
        raise SubmitError(f"Project directory not found: {project}")
    commit = _git(project, "rev-parse", "HEAD").strip()
    subject = _git(project, "log", "-1", "--format=%s").strip()
    dirty = [
        line for line in _git(project, "status", "--porcelain").splitlines() if line
    ]

    archive = subprocess.run(
        ["git", "-C", str(project), "archive", "--format=tar", "HEAD"],
        capture_output=True,
        check=True,
    ).stdout

    number = store.next_submission_number(unit.id)
    sub_dir = store.submission_dir(unit.id, number)
    src = sub_dir / "src"
    src.mkdir(parents=True)
    with tarfile.open(fileobj=io.BytesIO(archive)) as tar:
        tar.extractall(src, filter="data")

    # Reuse already-downloaded dependencies so each submission doesn't refetch them.
    packages = project / ".lake" / "packages"
    if packages.is_dir():
        shutil.copytree(packages, src / ".lake" / "packages", symlinks=True)

    store.write_meta(
        unit.id,
        number,
        {
            "unit": unit.id,
            "number": number,
            "created": store.now(),
            "commit": commit,
            "subject": subject,
            "dirty": dirty,
            "status": "queued",
            "message": "",
            "problems": [
                {"id": p.id, "title": p.title, "status": "pending", "output": ""}
                for p in unit.problems()
            ],
        },
    )
    return number


def grade_async(unit: store.Unit, number: int) -> None:
    threading.Thread(target=_grade, args=(unit, number), daemon=True).start()


def reset_for_regrade(unit: store.Unit, number: int) -> None:
    meta = store.read_meta(unit.id, number)
    if meta is None:
        raise SubmitError("No such submission")
    meta["status"] = "queued"
    meta["message"] = ""
    meta["problems"] = [
        {"id": p.id, "title": p.title, "status": "pending", "output": ""}
        for p in unit.problems()
    ]
    store.write_meta(unit.id, number, meta)


def _env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = Path.home() / ".elan" / "bin"
    env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def _run(cmd: list[str], cwd: Path, timeout: int) -> tuple[int, str]:
    try:
        result = subprocess.run(
            cmd,
            cwd=cwd,
            env=_env(),
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=timeout,
        )
    except FileNotFoundError:
        return 127, f"Command not found: {cmd[0]} (is Lean installed via elan?)"
    except subprocess.TimeoutExpired as e:
        output = e.output if isinstance(e.output, str) else ""
        return 124, f"{output}\nTimed out after {timeout} seconds."
    return result.returncode, result.stdout


def _grade(unit: store.Unit, number: int) -> None:
    with _grading_lock:
        meta = store.read_meta(unit.id, number)
        if meta is None:
            return
        try:
            _grade_locked(unit, number, meta)
        except Exception:
            meta["status"] = "error"
            meta["message"] = traceback.format_exc()
            store.write_meta(unit.id, number, meta)


def _grade_locked(unit: store.Unit, number: int, meta: dict) -> None:
    sub_dir = store.submission_dir(unit.id, number)
    src = sub_dir / "src"
    problems = {p.id: p for p in unit.problems()}

    meta["status"] = "running"
    meta["message"] = "Building project…"
    store.write_meta(unit.id, number, meta)

    code, output = _run(["lake", "build"], src, BUILD_TIMEOUT)
    (sub_dir / "build.log").write_text(output)
    if code != 0:
        meta["status"] = "failed"
        meta["message"] = "Build failed; see the build log."
        for result in meta["problems"]:
            result["status"] = "skipped"
        store.write_meta(unit.id, number, meta)
        return

    meta["message"] = ""
    for result in meta["problems"]:
        problem = problems.get(result["id"])
        if problem is None:
            result["status"] = "skipped"
            result["output"] = "Problem file no longer exists."
            continue
        result["status"] = "running"
        store.write_meta(unit.id, number, meta)

        code, output = _run(
            ["lake", "env", "lean", str(problem.path)], src, PROBLEM_TIMEOUT
        )
        if code != 0:
            result["status"] = "failed"
        elif "sorryAx" in output:
            result["status"] = "failed"
            output = "A required proof depends on `sorry`.\n\n" + output
        else:
            result["status"] = "passed"
        result["output"] = output.strip()
        store.write_meta(unit.id, number, meta)

    passed = all(r["status"] == "passed" for r in meta["problems"])
    meta["status"] = "passed" if passed else "failed"
    store.write_meta(unit.id, number, meta)
