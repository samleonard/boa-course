"""The local course website."""

from __future__ import annotations

import os
from pathlib import Path

from flask import (
    Flask,
    Response,
    abort,
    flash,
    redirect,
    render_template,
    request,
    url_for,
)
from markdown_it import MarkdownIt
from markupsafe import Markup
from pygments import highlight
from pygments.formatters import HtmlFormatter
from pygments.lexers import get_lexer_by_name
from pygments.util import ClassNotFound

from course import grader, store

app = Flask(__name__)
app.secret_key = "local-only"

LEXER_ALIASES = {"lean": "lean4"}


def highlight_code(code: str, lang: str, _attrs: str) -> str:
    """Syntax-highlight a fenced code block; markdown-it wraps the result in <pre><code>."""
    if not lang:
        return ""  # markdown-it escapes and renders it as plain text
    try:
        lexer = get_lexer_by_name(LEXER_ALIASES.get(lang, lang))
    except ClassNotFound:
        return ""
    return highlight(code, lexer, HtmlFormatter(nowrap=True))


# CommonMark, so nested lists with two-space indents and code blocks inside list
# items render the same way they do on GitHub.
md = MarkdownIt("commonmark", {"highlight": highlight_code}).enable("table")


def render_markdown(text: str) -> Markup:
    return Markup(md.render(text))


def render_file(path: Path) -> Markup | None:
    return render_markdown(path.read_text()) if path.is_file() else None


@app.context_processor
def inject_nav() -> dict:
    return {"nav_units": store.load_units()}


@app.get("/static/pygments.css")
def pygments_css() -> Response:
    css = HtmlFormatter(style="github-dark").get_style_defs("pre")
    return Response(css, mimetype="text/css")


@app.get("/")
def index() -> str:
    units = [(u, store.latest_submission(u.id)) for u in store.load_units()]
    return render_template("index.html", units=units, project=store.project_path())


@app.get("/doc/<name>")
def doc(name: str) -> str:
    path = store.doc_path(name)
    if path is None or not path.is_file():
        abort(404)
    return render_template("doc.html", body=render_file(path), title=path.stem.title())


@app.get("/unit/<unit_id>")
def unit(unit_id: str) -> str:
    u = store.get_unit(unit_id) or abort(404)
    tab = request.args.get("tab", "assignment")
    body = render_file(u.lecture if tab == "lecture" else u.assignment)
    return render_template(
        "unit.html",
        unit=u,
        tab=tab,
        body=body,
        submissions=store.list_submissions(u.id),
        project=store.project_path(),
    )


@app.post("/unit/<unit_id>/submit")
def submit(unit_id: str) -> Response:
    u = store.get_unit(unit_id) or abort(404)
    project = store.project_path()
    if project is None:
        flash("Set your project path first.")
        return redirect(url_for("settings"))
    try:
        number = grader.snapshot(u, project)
    except grader.SubmitError as e:
        flash(str(e))
        return redirect(url_for("unit", unit_id=unit_id))
    grader.grade_async(u, number)
    return redirect(url_for("submission", unit_id=unit_id, number=number))


@app.get("/submission/<unit_id>/<int:number>")
def submission(unit_id: str, number: int) -> str:
    u = store.get_unit(unit_id) or abort(404)
    meta = store.read_meta(unit_id, number) or abort(404)
    feedback = store.read_optional(unit_id, number, "feedback.md")
    return render_template(
        "submission.html",
        unit=u,
        meta=meta,
        build_log=store.read_optional(unit_id, number, "build.log"),
        feedback=render_markdown(feedback) if feedback else None,
        in_progress=meta["status"] in ("queued", "running"),
    )


@app.post("/submission/<unit_id>/<int:number>/regrade")
def regrade(unit_id: str, number: int) -> Response:
    u = store.get_unit(unit_id) or abort(404)
    grader.reset_for_regrade(u, number)
    grader.grade_async(u, number)
    return redirect(url_for("submission", unit_id=unit_id, number=number))


@app.route("/settings", methods=["GET", "POST"])
def settings() -> str | Response:
    current = store.load_settings()
    if request.method == "POST":
        path = Path(request.form.get("project_path", "").strip()).expanduser()
        if not (path / ".git").exists():
            flash(f"{path} is not a git repository.")
        else:
            current["project_path"] = str(path)
            store.save_settings(current)
            flash("Saved.")
            return redirect(url_for("settings"))
    return render_template("settings.html", settings=current)


def resume_interrupted() -> None:
    """Regrade submissions left unfinished when the server last stopped."""
    for u in store.load_units():
        for meta in store.list_submissions(u.id):
            if meta["status"] in ("queued", "running"):
                grader.reset_for_regrade(u, meta["number"])
                grader.grade_async(u, meta["number"])


def main() -> None:
    port = int(os.environ.get("PORT", "5050"))
    resume_interrupted()
    print(f"Course site: http://127.0.0.1:{port}/")
    app.run(host="127.0.0.1", port=port, debug=False)
