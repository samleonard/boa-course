"""Course content (units, problems, docs) and local state (settings, submissions)."""

from __future__ import annotations

import json
import tomllib
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
UNITS_DIR = ROOT / "content" / "units"
STATE_DIR = ROOT / "state"
SUBMISSIONS_DIR = STATE_DIR / "submissions"
SETTINGS_FILE = STATE_DIR / "settings.json"

DOCS = {
    "syllabus": ROOT / "SYLLABUS.md",
    "language": ROOT / "LANGUAGE.md",
    "platform": ROOT / "PLATFORM.md",
}


# --- content ---------------------------------------------------------------


@dataclass(frozen=True)
class Problem:
    id: str
    title: str
    path: Path


@dataclass(frozen=True)
class Unit:
    id: str
    title: str
    path: Path

    @property
    def lecture(self) -> Path:
        return self.path / "lecture.md"

    @property
    def assignment(self) -> Path:
        return self.path / "assignment.md"

    def problems(self) -> list[Problem]:
        grader = self.path / "grader"
        if not grader.is_dir():
            return []
        return [_load_problem(p) for p in sorted(grader.glob("P*.lean"))]


def _load_problem(path: Path) -> Problem:
    """A problem's title comes from a `-- title: ...` line at the top of its file."""
    title = path.stem
    for line in path.read_text().splitlines()[:5]:
        if line.startswith("-- title:"):
            title = line.removeprefix("-- title:").strip()
            break
    return Problem(id=path.stem, title=title, path=path)


def load_units() -> list[Unit]:
    units = []
    for unit_dir in sorted(UNITS_DIR.iterdir()):
        config = unit_dir / "unit.toml"
        if config.is_file():
            data = tomllib.loads(config.read_text())
            units.append(Unit(id=unit_dir.name, title=data["title"], path=unit_dir))
    return units


def get_unit(unit_id: str) -> Unit | None:
    return next((u for u in load_units() if u.id == unit_id), None)


def doc_path(name: str) -> Path | None:
    return DOCS.get(name.lower().removesuffix(".md"))


# --- settings --------------------------------------------------------------


def load_settings() -> dict[str, Any]:
    if SETTINGS_FILE.is_file():
        return json.loads(SETTINGS_FILE.read_text())
    return {}


def save_settings(settings: dict[str, Any]) -> None:
    STATE_DIR.mkdir(parents=True, exist_ok=True)
    SETTINGS_FILE.write_text(json.dumps(settings, indent=2))


def project_path() -> Path | None:
    value = load_settings().get("project_path")
    return Path(value).expanduser() if value else None


# --- submissions -----------------------------------------------------------
#
# state/submissions/<unit>/<NNN>/
#   meta.json    status, commit, per-problem results
#   src/         the snapshot
#   build.log
#   feedback.md  optional written review


def submission_dir(unit_id: str, number: int) -> Path:
    return SUBMISSIONS_DIR / unit_id / f"{number:03d}"


def next_submission_number(unit_id: str) -> int:
    existing = [
        int(p.name) for p in (SUBMISSIONS_DIR / unit_id).glob("[0-9][0-9][0-9]")
    ]
    return max(existing, default=0) + 1


def read_meta(unit_id: str, number: int) -> dict[str, Any] | None:
    path = submission_dir(unit_id, number) / "meta.json"
    return json.loads(path.read_text()) if path.is_file() else None


def write_meta(unit_id: str, number: int, meta: dict[str, Any]) -> None:
    path = submission_dir(unit_id, number) / "meta.json"
    tmp = path.with_suffix(".tmp")
    tmp.write_text(json.dumps(meta, indent=2))
    tmp.replace(path)


def list_submissions(unit_id: str) -> list[dict[str, Any]]:
    """All submissions for a unit, newest first."""
    metas = []
    for path in (SUBMISSIONS_DIR / unit_id).glob("[0-9][0-9][0-9]/meta.json"):
        metas.append(json.loads(path.read_text()))
    return sorted(metas, key=lambda m: m["number"], reverse=True)


def latest_submission(unit_id: str) -> dict[str, Any] | None:
    subs = list_submissions(unit_id)
    return subs[0] if subs else None


def read_optional(unit_id: str, number: int, filename: str) -> str | None:
    path = submission_dir(unit_id, number) / filename
    return path.read_text() if path.is_file() else None


def now() -> str:
    return datetime.now().isoformat(timespec="seconds")
