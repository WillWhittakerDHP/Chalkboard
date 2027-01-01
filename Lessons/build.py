#!/usr/bin/env python3
"""Build the hosted lessons into a static directory.

    python3 Lessons/build.py --out DIR [--commit SHA]

The public directory at / links to /slides/. That page and /books/ say "Coming soon." until a lesson is served there.
The /enter page accepts invitation tokens for named feedback. Each lesson version is a digest
of its source files, so answers stay comparable across deploys that leave the lesson unchanged.

Each lesson directory holds a lesson.json naming its shell, styles, engine (models, UI) and content (stations,
questions, and the cases it teaches with: each original with its sha256).
"""
import argparse, os, hashlib, html, json, pathlib, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
REPO = pathlib.Path(os.environ.get("CASCADE_LESSONS_REPO") or HERE.parent)   # VERSIONS.json


def die(msg):
    sys.exit(f"build: {msg}")


def cases_js(lesson_dir, spec):
    cases = json.loads((lesson_dir / spec).read_text(encoding="utf-8"))
    for cid, c in cases.items():
        if hashlib.sha256(c["original"].encode("utf-8")).hexdigest() != c["sha"]:
            die(f"the original of {cid} does not match its recorded sha256")
    return "(function(){var C=" + json.dumps(cases, ensure_ascii=False) + \
        ";for(var k in C)window.App.cases[k]=C[k];})();\n\n"


def digest(lesson_dir, lesson):
    files = [lesson["shell"], lesson["styles"], *lesson["engine"], lesson["cases"], *lesson["content"], "lesson.json"]
    h = hashlib.sha256()
    for rel in files:
        h.update(rel.encode() + b"\0" + (lesson_dir / rel).read_bytes() + b"\0")
    return h.hexdigest()[:12]


def stamp(page, lesson, commit, version):
    t = lesson["teaches"]
    label = f"teaches {t['label']} · lesson {version[:7]}" + (f" · build {commit[:7]}" if commit else "")
    if "{{VERSION}}" not in page:
        die("the shell has no {{VERSION}}")
    page = page.replace("{{VERSION}}", html.escape(label), 1)
    meta = (f'<meta name="lesson-id" content="{html.escape(lesson["id"])}">'
            f'<meta name="lesson-version" content="{html.escape(version)}">'
            f'<meta name="cascade-teaches" content="{html.escape(t["foundation"])}">'
            f'<meta name="lesson-build" content="{html.escape(commit or "")}">')
    return page.replace("<title>", meta + "<title>", 1)


def build_lesson(lesson_dir, commit):
    lesson = json.loads((lesson_dir / "lesson.json").read_text(encoding="utf-8"))
    rd = lambda rel: (lesson_dir / rel).read_text(encoding="utf-8")
    parts = []
    for rel in lesson["engine"]:
        parts.append(f"/* {pathlib.Path(rel).name} */\n" + rd(rel))
    parts.append("/* cases.js */\n" + cases_js(lesson_dir, lesson["cases"]))
    for rel in lesson["content"]:
        parts.append(f"/* {pathlib.Path(rel).name} */\n" + rd(rel))
    scripts = "".join(parts)
    page = rd(lesson["shell"]).replace("{{STYLES}}", rd(lesson["styles"]), 1).replace("{{SCRIPTS}}", scripts, 1)
    version = digest(lesson_dir, lesson)
    return lesson, version, stamp(page, lesson, commit, version)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", required=True, type=pathlib.Path)
    ap.add_argument("--commit", default="")
    a = ap.parse_args()
    commit = a.commit
    if not commit:
        try:
            commit = subprocess.run(["git", "-C", str(HERE), "rev-parse", "HEAD"], capture_output=True,
                                    text=True, check=True).stdout.strip()
        except (OSError, subprocess.CalledProcessError):
            commit = ""
    a.out.mkdir(parents=True, exist_ok=True)
    built = []
    for lj in sorted(HERE.glob("*/lesson.json")):
        lesson, version, page = build_lesson(lj.parent, commit)
        dest = a.out / lesson["path"].strip("/")
        if not dest.resolve().is_relative_to(a.out.resolve()):
            raise SystemExit(f"{lj}: path leaves the site: {lesson['path']}")
        dest.mkdir(parents=True, exist_ok=True)
        (dest / "index.html").write_text(page, encoding="utf-8")
        built.append({"id": lesson["id"], "path": lesson["path"], "version": version,
                      "teaches": lesson["teaches"]["foundation"],
                      "sha256": hashlib.sha256(page.encode("utf-8")).hexdigest()})
    adopted = json.loads((REPO / "VERSIONS.json").read_text(encoding="utf-8"))["cascade"]["active_release"]
    (a.out / "index.html").write_text((HERE / "home.html").read_text(encoding="utf-8").replace("{{ADOPTED}}", adopted, 1), encoding="utf-8")
    work = a.out / "work"
    work.mkdir(exist_ok=True)
    for asset in ("index.html", "questions.js", "work.js", "work.css", "outline.js", "outline.css"):
        (work / asset).write_bytes((HERE / "work" / asset).read_bytes())
    for name in ("Slides", "Books"):
        page = a.out / name.lower() / "index.html"
        if f"/{name.lower()}/" not in {b["path"] for b in built}:
            page.parent.mkdir(exist_ok=True)
            page.write_text((HERE / "soon.html").read_text(encoding="utf-8").replace("{{NAME}}", name), encoding="utf-8")
    (a.out / "enter.html").write_text((HERE / "enter.html").read_text(encoding="utf-8"), encoding="utf-8")
    (a.out / "version.json").write_text(json.dumps({"build": commit, "lessons": built}, indent=1) + "\n")
    for b in built:
        print(f"built {b['id']} at {b['path']} (lesson {b['version']}, teaches {b['teaches']})")


if __name__ == "__main__":
    main()
