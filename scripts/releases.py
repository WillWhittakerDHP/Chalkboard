#!/usr/bin/env python3
"""What is released: software versions computed from what changed, the table of releases, and an edition's manifest.

    releases.py software [--repo DIR] [--at REV]     each component: its version, the commit that set it, what changed
                                                     since, and the version those changes call for
    releases.py check [--repo DIR]                   a commit that sets a version sets at least the one called for
    releases.py table [--repo DIR]                   every release: software from Git, mathematics from VERSIONS.json
    releases.py manifest [--leave-out MODULE ...]    the modules an edition of today's mathematics would hold, and
                                                     whether they are closed under import (no Lean; nothing is adopted)
    releases.py candidate X.Y.Z[-rc.N] DIR           the sources of such an edition in DIR, the same bytes for the same commit;
                                                     without -rc.N, of the edition itself

A component is an entry of `software` in VERSIONS.json (or, with --repo, of release.json there):

    "chalkboard": {"name": "Chalkboard", "version": "1.0.0", "paths": ["CascadeServer/"], "interface": {"tools": "DIR"}}

Its release is the commit that set `version`, so no tag or record has to agree with it. Every other commit is that release and
the changes since: 1.0.0+3.g<commit>. The version called for follows from what others depend on:

    major   something they use went away or now asks for more: a tool, a parameter, a new required parameter; a migration that
            databases have already run, changed or removed
    minor   something was added: a tool, an optional parameter; a migration, after which the earlier code cannot come back
    patch   anything else under `paths`

`tools` reads the signatures of the functions under `@mcp.tool` at each commit; `migrations` the files of a directory. Neither
sees a change of behaviour behind an unchanged signature: whoever sets the version may always go higher.

The mathematics is versioned by comparison, never here: CascadeMemory/consolidation/compare.py classifies every declaration of
the last edition, and the server gives the result with `lab_status`.
"""
import argparse
import ast
import functools
import hashlib
import importlib.util
import io
import json
import re
import subprocess
import sys
import tempfile
import zipfile
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
LEVELS = ("none", "patch", "minor", "major")
VERSION = re.compile(r"(\d+)\.(\d+)\.(\d+)")
PACKAGES = {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq", "Plausible", "ProofWidgets", "ImportGraph", "LeanSearchClient", "Cli"}


class Problem(Exception):
    pass


class Git:
    def __init__(self, repo):
        self.repo = Path(repo)

    def __call__(self, *a, ok=(0,)):
        r = subprocess.run(["git", "-c", f"safe.directory={self.repo}", "-C", str(self.repo), *a], capture_output=True, text=True)
        if r.returncode not in ok:
            raise Problem(f"git {a[0]}: {r.stderr.strip()[-300:]}")
        return r.stdout if r.returncode == 0 else None

    def show(self, rev, path):
        return self("show", f"{rev}:{path}", ok=(0, 128))

    def files(self, rev, path):
        """{path: blob} under a directory."""
        rows = (self("ls-tree", "-r", rev, "--", path) or "").splitlines()
        return {r.split("\t", 1)[1]: r.split()[2] for r in rows}


def registry(git, rev):
    """(file, {component: entry}) as `rev` declares them."""
    for name in ("release.json", "VERSIONS.json"):
        text = git.show(rev, name)
        if text and (found := json.loads(text).get("software")):
            return name, found
    return None, {}


# ------------------------------------------------------------------------------------------------- what others depend on
def tools(git, rev, where):
    """{tool: {parameter: required}} of every function under `@….tool(…)` in the Python files of a directory."""
    out = {}
    for path in git.files(rev, where):
        if not path.endswith(".py"):
            continue
        for f in ast.walk(ast.parse(git.show(rev, path))):
            if isinstance(f, (ast.FunctionDef, ast.AsyncFunctionDef)) and any(
                    isinstance(d, ast.Call) and isinstance(d.func, ast.Attribute) and d.func.attr == "tool" for d in f.decorator_list):
                a = f.args
                free = len(a.posonlyargs + a.args) - len(a.defaults)
                out[f.name] = {**{x.arg: i < free for i, x in enumerate(a.posonlyargs + a.args)},
                               **{x.arg: d is None for x, d in zip(a.kwonlyargs, a.kw_defaults)}}
    return out


def tools_changed(git, a, b, where):
    was, now, out = tools(git, a, where), tools(git, b, where), []
    out += [("major", f"tool {t} is gone") for t in sorted(was.keys() - now)]
    out += [("minor", f"tool {t} is new") for t in sorted(now.keys() - was)]
    for t in sorted(was.keys() & now):
        p, q = was[t], now[t]
        out += [("major", f"{t} no longer takes {x}") for x in sorted(p.keys() - q)]
        out += [("major", f"{t} now requires {x}") for x in sorted(q) if q[x] and not p.get(x)]
        out += [("minor", f"{t} takes {x}") for x in sorted(q.keys() - p) if not q[x]]
    return out


def migrations_changed(git, a, b, where):
    was, now = ({p: s for p, s in git.files(r, where).items() if not p.endswith(".md")} for r in (a, b))
    name = lambda p: p.rsplit("/", 1)[-1]                                                     # noqa: E731
    return [("major", f"migration {name(p)} is gone or changed") for p in sorted(was) if now.get(p) != was[p]] + \
           [("minor", f"migration {name(p)} is new") for p in sorted(now.keys() - was)]


INTERFACES = {"tools": tools_changed, "migrations": migrations_changed}


# ---------------------------------------------------------------------------------------------------------- software
def releases(git, key, rev="HEAD"):
    """[(version, commit)] of a component, newest first: the commits that set its version."""
    file, now = registry(git, rev)
    if key not in now:
        raise Problem(f"{key}: no such component")
    out, rows = [], (git("log", "--first-parent", "--format=%H %P", rev, "--", file) or "").splitlines()
    for row in rows:
        commit, *parents = row.split()
        mine = registry(git, commit)[1].get(key)
        before = registry(git, parents[0])[1].get(key) if parents else None
        if mine and (not before or before["version"] != mine["version"]):
            out.append((mine["version"], commit))
    return out


def raised(version, level):
    m = VERSION.fullmatch(version)
    if not m:
        raise Problem(f"{version}: a version is three numbers")
    x, y, z = map(int, m.groups())
    return {"none": version, "patch": f"{x}.{y}.{z + 1}", "minor": f"{x}.{y + 1}.0", "major": f"{x + 1}.0.0"}[level]


def called_for(git, entry, since, rev):
    """What changed between two commits and the version it calls for."""
    changed = (git("diff", "--name-only", since, rev, "--", *entry["paths"]) or "").splitlines()
    why = [("patch", f"{len(changed)} files changed")] if changed else []
    for kind, where in entry.get("interface", {}).items():
        why += INTERFACES[kind](git, since, rev, where)
    level = max((w[0] for w in why), key=LEVELS.index, default="none")
    return {"level": level, "because": [f"{a}: {b}" for a, b in why if a == level or a == "major"][:40], "files": len(changed)}


def software(git, rev="HEAD"):
    commit, out = git("rev-parse", rev + "^{commit}").strip(), {}
    for key, entry in registry(git, commit)[1].items():
        version, released = releases(git, key, commit)[0]
        since = int(git("rev-list", "--count", f"{released}..{commit}", "--", *entry["paths"]))
        need = called_for(git, entry, released, commit)
        out[key] = {"name": entry["name"], "version": version, "released_at": released, "commit": commit,
                    "is": version if not need["files"] else f"{version}+{since}.g{commit[:12]}",
                    "next": raised(version, need["level"]), **need}
    return out


def check(git, rev="HEAD"):
    """The breaches of a commit that sets a version, and of any registry that says something else than its commit."""
    bad, commit = [], git("rev-parse", rev + "^{commit}").strip()
    for key, entry in registry(git, commit)[1].items():
        if not VERSION.fullmatch(entry.get("version", "")) or not entry.get("name") or not entry.get("paths") \
                or set(entry.get("interface", {})) - set(INTERFACES):
            bad.append(f"{key}: name, version (three numbers), paths, and an interface of {', '.join(INTERFACES)}")
            continue
        rows = releases(git, key, commit)
        if len(rows) < 2 or rows[0][1] != commit:
            continue
        (version, _), (before, at) = rows[:2]
        need = called_for(git, entry, at, commit)
        least = raised(before, need["level"] if need["level"] != "none" else "patch")
        if tuple(map(int, version.split("."))) < tuple(map(int, least.split("."))):
            bad.append(f"{key}: {version} after {before}, and the changes since call for {least} ({'; '.join(need['because'][:3])})")
    return bad


def table(git, rev="HEAD"):
    rows = [{"what": e["name"], "version": v, "commit": c, "on": git("show", "-s", "--format=%cs", c).strip()}
            for k, e in registry(git, rev)[1].items() for v, c in releases(git, k, rev)]
    text = git.show(rev, "VERSIONS.json")
    v = json.loads(text) if text else {}
    for name, r in (v.get("cascade") or {}).get("releases", {}).items():
        f = v["foundations"][r["source"]]
        rows.append({"what": "Cascade (mathematics)", "version": name, "commit": f["source_commit"], "status": r["status"], "tag": r["tag"],
                     "builds": r["builds"], "archive_sha256": f["archive_sha256"], "runtime": f["runtime"]["build_key"]})
    return rows


# --------------------------------------------------------------------------------------------------- an edition's manifest
CORPUS = re.compile(r"NATIVE/LEAN/(?:CascadeMemory/|CorpusAudit\.lean$)|NATIVE/EDITION\.json$")


def foundation_modules(repo=REPO):
    """{module: its imports} of the adopted release, from the archive the registry pins, and the release's row. The corpus of a
    release that `edition` made is not among them: the next edition takes the corpus of its own commit, and only that."""
    v = json.loads((repo / "VERSIONS.json").read_text())
    f = v["foundations"][v["cascade"]["releases"][v["cascade"]["active_release"]]["source"]]
    raw = (repo / f["archive"]).read_bytes()
    if hashlib.sha256(raw).hexdigest() != f["archive_sha256"]:
        raise Problem(f"{f['archive']} is not the registered archive")
    out = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        for n in z.namelist():
            if n.endswith(".lean") and "/LEAN/" in n and not CORPUS.match(n):
                imports = re.findall(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+(?:all\s+)?([\w.«»'-]+)", z.read(n).decode(), re.M)
                out[n.split("/LEAN/", 1)[1][:-5].replace("/", ".")] = imports
    return out, v["cascade"]


@functools.lru_cache(1)
def sources(repo):
    """The adopted release's modules, the registry's row for it, and the corpus's import graph with its module names."""
    spec = importlib.util.spec_from_file_location("tree_of_this_repository", repo / "CascadeMemory/consolidation/tree.py")
    tree = importlib.util.module_from_spec(spec)            # each repository's own: an imported one would stay the first's
    spec.loader.exec_module(tree)
    graph, external, loose = tree.graph()
    return (*foundation_modules(repo), graph, external, loose, {rel: tree.module_of(rel) for rel in graph})


def manifest(leave_out=(), repo=REPO):
    """Library roots of an edition holding the adopted mathematics and the corpus, less what is left out, and every import that
    would not resolve. The adopted release's engineering (its audit, tests, controls, benchmarks, clients) is not mathematics."""
    engineering = {"Audit", "Main", "Docs", "tests", "controls", "bench", "clients", "scripts", "META", "lakefile"}
    adopted, cascade, graph, external, loose, name = sources(repo)
    held = {m: d for m, d in adopted.items() if m.split(".")[0] not in engineering}
    held.update({name[r]: [name[d] for d in graph[r]] + external[r] for r in graph})
    out = set(leave_out)
    if unknown := out - held.keys():
        raise Problem(f"not a module of the mathematics: {', '.join(sorted(unknown))}")
    kept = {m: d for m, d in held.items() if m not in out}
    missing = sorted({(m, d) for m, ds in kept.items() for d in ds if d not in kept and d.split(".")[0] not in PACKAGES})
    used = {d for ds in kept.values() for d in ds}
    body = json.dumps(sorted((m, sorted(d)) for m, d in kept.items())).encode()
    git = Git(repo)
    return {"schema": "CASCADE-EDITION-MANIFEST-1", "revision": git("rev-parse", "HEAD").strip(),
            "clean": not (git("status", "--porcelain", "--", "CascadeMemory", "sources", "VERSIONS.json") or "").strip(),
            "over": cascade["active_release"], "build": cascade["releases"][cascade["active_release"]]["ordinary_build"],
            "generator": hashlib.sha256(Path(__file__).read_bytes()).hexdigest()[:16],
            "modules": {"adopted": sum(m in adopted for m in kept), "corpus": sum(m not in adopted for m in kept)},
            "left_out": sorted(out), "closed": not missing and not loose,
            "unresolved_imports": [{"module": m, "imports": d, "left_out": d in out} for m, d in missing[:200]],
            "modules_sha256": hashlib.sha256(body).hexdigest(), "roots": sorted(m for m in kept if m not in used)}


# ------------------------------------------------------------------------------------------- a candidate edition's sources
AUDIT = """import Audit
{imports}

/-!
# CorpusAudit — the whole edition in one environment

Generated by `scripts/releases.py candidate` of the environment repository. It imports the adopted library with its audit and
every module of the corpus, so two modules that could not stand together would fail here. It then checks, over what the
corpus declares: no axiom but `propext`, `Classical.choice` and `Quot.sound` is reached, and no compiler substitution is made
that the adopted library's own audit would refuse.
-/

open Lean Elab Command

namespace CorpusAudit

def inCorpus (env : Environment) (c : Name) : Bool := match env.getModuleIdxFor? c with
  | some i => (`CascadeMemory).isPrefixOf env.header.moduleNames[i.toNat]!
  | none => false

elab "#audit_corpus" : command => do
  let env ← getEnv
  let own := env.constants.toList.filter fun (c, _) => inCorpus env c
  let mut seen : NameSet := {{}}
  let mut stack : Array Name := (own.map (·.1)).toArray
  let mut axs : NameSet := {{}}
  while h : stack.size > 0 do
    let c := stack.back
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some ci := env.find? c | throwError "unknown constant {{c}}"
    if ci matches .axiomInfo _ then axs := axs.insert c
    let more := match ci with
      | .inductInfo i => i.ctors.toArray
      | _ => #[]
    for u in ci.type.getUsedConstants ++ ((Audit.valueOf? ci).map (·.getUsedConstants)).getD #[] ++ more do
      if !seen.contains u then stack := stack.push u
  let extra := axs.toList.filter fun a => !([``propext, ``Classical.choice, ``Quot.sound].contains a)
  if !extra.isEmpty then throwError m!"non-standard axioms are reached: {{extra}}"
  let (bad, pairs, partials) ← Audit.substitutionReport (inCorpus env)
  if !bad.isEmpty then throwError m!"implemented_by, extern or unsafe in the corpus: {{bad.toList}}"
  let mods := env.header.moduleNames.filter fun m => (`CascadeMemory).isPrefixOf m
  logInfo m!"corpus audit: {{mods.size}} modules, {{own.length}} constants beside the adopted library; axioms reached: {{axs.toList}}; compiler substitutions: none apart from {{pairs}} declarations of generated constructor-index pairs; partial definitions: {{partials.toList}}"

end CorpusAudit

#audit_corpus
"""
LIBRARY = """
# The research corpus, as a second library with its own module root. `CorpusAudit` holds both libraries in one environment.
[[lean_lib]]
name = "CascadeMemory"
globs = ["CascadeMemory.+"]

[[lean_lib]]
name = "CorpusAudit"
"""


def candidate(version, out, repo=REPO):
    """`edition` of the commit checked out in `repo`, from a clone of it: what only the working tree holds, ignored files and
    edits Git was told to overlook included, is no part of a commit and reaches no candidate."""
    with tempfile.TemporaryDirectory(prefix="candidate-") as t:
        clone = Path(t) / "repo"
        subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", str(repo), str(clone)], check=True)
        subprocess.run(["git", "-C", str(clone), "checkout", "-q", "--detach", Git(repo)("rev-parse", "HEAD").strip()], check=True)
        if Path(__file__).read_bytes() != (clone / "scripts/releases.py").read_bytes():
            raise Problem("this packager is not the commit's: commit it, or run the commit's own")
        return edition(version, out, clone)


def edition(version, out, repo):
    """The sources of a candidate edition, laid down in `out`: the adopted release as its archive holds it, the corpus of this
    commit beside it under its own module root, an audit of both together, and NATIVE/EDITION.json, which pins what they are
    made and checked with. The same commit gives the same bytes. It names a number and adopts nothing."""
    if not re.fullmatch(r"\d+\.\d+\.\d+(-rc\.\d+)?", version):
        raise Problem("an edition's version is X.Y.Z, and a candidate's X.Y.Z-rc.N")
    out = Path(out).resolve()
    if out.exists() and any(p.name != ".git" for p in out.iterdir()):
        raise Problem(f"{out} is not empty")
    made = manifest(repo=repo)
    if not made["closed"] or not made["clean"]:
        raise Problem("the edition is not closed under import, or its sources are not those of a commit")
    v = json.loads((repo / "VERSIONS.json").read_text())
    base = v["cascade"]["active_release"]
    f = v["foundations"][v["cascade"]["releases"][base]["source"]]
    with zipfile.ZipFile(repo / f["archive"]) as z:
        for n in z.namelist():
            if n.startswith("NATIVE/") and not n.endswith("/") and not CORPUS.match(n):
                if ".." in Path(n).parts:
                    raise Problem(f"unsafe path {n}")
                (out / n).parent.mkdir(parents=True, exist_ok=True)
                (out / n).write_bytes(z.read(n))
    _, _, graph, _, _, name = sources(repo)
    lean = out / "NATIVE/LEAN"
    if not graph:
        raise Problem("the corpus holds no module")
    for rel in graph:
        if name[rel] != "CascadeMemory." + rel[:-5].replace("/", "."):
            raise Problem(f"{rel} is not a module of the corpus's own root")
        to = lean / "CascadeMemory" / rel
        to.parent.mkdir(parents=True, exist_ok=True)
        to.write_bytes((repo / "CascadeMemory" / rel).read_bytes())
    (lean / "CorpusAudit.lean").write_text(AUDIT.format(imports="\n".join(f"import {name[r]}" for r in sorted(graph))))
    lake = (lean / "lakefile.toml").read_text().replace(LIBRARY.lstrip("\n") + "\n", "").replace(', "CascadeMemory", "CorpusAudit"]', "]")
    targets = re.search(r"(?m)^defaultTargets = \[(.*)\]$", lake)
    first = lake.index("[[lean_exe]]")
    lake = lake[:first] + LIBRARY.lstrip("\n") + "\n" + lake[first:]
    lake = lake.replace(targets[0], f'defaultTargets = [{targets[1]}, "CascadeMemory", "CorpusAudit"]')
    (lean / "lakefile.toml").write_text(lake)
    listed = lean.parent / "BOOK/SOURCES.sha256"             # the book lists the sources beside it, as its own check reads it
    have = {x.split("  ", 1)[1] for x in listed.read_text().splitlines() if not CORPUS.match("NATIVE/" + x.split("  ", 1)[1])} | {f"LEAN/CascadeMemory/{r}" for r in graph} | {"LEAN/CorpusAudit.lean"}
    listed.write_text("".join(f"{hashlib.sha256((lean.parent / n).read_bytes()).hexdigest()}  {n}\n" for n in sorted(have)))
    build = v["cascade"]["builds"][v["cascade"]["releases"][base]["ordinary_build"]]
    tool = v["toolchains"][build["toolchain"]]
    digest = lambda paths: hashlib.sha256("\n".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  {p.relative_to(repo).as_posix()}"  # noqa: E731
                                                    for p in sorted(paths)).encode()).hexdigest()
    engine = repo / "CascadeMemory/consolidation"
    doc = {"schema": "CASCADE-EDITION-1", "version": version, "standing": "candidate: adopted by nobody" if "-rc." in version else "edition: adopted when VERSIONS.json of the environment repository says so", "over": base,
           "adopted": {"commit": f["source_commit"], "archive_sha256": f["archive_sha256"], "native_manifest_sha256": f["native_manifest_sha256"],
                       "modules": made["modules"]["adopted"]},
           "corpus": {"repository": "WillWhittakerDHP/Chalkboard", "commit": made["revision"], "root": "CascadeMemory",
                      "tree": Git(repo)("rev-parse", "HEAD:CascadeMemory").strip(), "modules": made["modules"]["corpus"]},
           "modules_sha256": made["modules_sha256"],
           "toolchain": {k: tool[k] for k in ("elan", "lean_commit", "release_tarball_sha256")},
           "mathlib": {"rev": build["mathlib_rev"], "tag": build["mathlib_tag"]},
           "made_with": {"chalkboard": made["revision"], "chalkboard_version": v["software"]["chalkboard"]["version"],
                         "laboratory": {"version": v["lab"]["version"], "manifest_sha256": hashlib.sha256((repo / v["lab"]["manifest"]).read_bytes()).hexdigest()},
                         "runtime": v["runtime"]["version"], "packager_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                         "discovery_and_comparison_sha256": digest(p for p in engine.iterdir() if p.suffix in (".py", ".lean", ".json"))}}
    (out / "NATIVE/EDITION.json").write_text(json.dumps(doc, indent=1) + "\n")
    rows = sorted((p.relative_to(out / "NATIVE").as_posix(), hashlib.sha256(p.read_bytes()).hexdigest()) for p in (out / "NATIVE").rglob("*") if p.is_file())
    listed = "".join(f"{d}  ./{n}\n" for n, d in rows)
    (out / "NATIVE_MANIFEST.sha256").write_text(listed)
    return {**doc, "files": len(rows), "native_manifest_sha256": hashlib.sha256(listed.encode()).hexdigest(), "written": str(out)}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for c in ("software", "check", "table"):
        p = sub.add_parser(c)
        p.add_argument("--repo", default=REPO); p.add_argument("--at", default="HEAD")
    sub.add_parser("manifest").add_argument("--leave-out", nargs="*", default=[])
    p = sub.add_parser("candidate"); p.add_argument("version"); p.add_argument("out")
    a = ap.parse_args(argv)
    try:
        if a.cmd == "candidate":
            print(json.dumps(candidate(a.version, a.out), indent=1))
            return 0
        if a.cmd == "manifest":
            out = manifest(a.leave_out)
            print(json.dumps(out, indent=1))
            return 0 if out["closed"] else 1
        git = Git(a.repo)
        out = {"software": software, "check": check, "table": table}[a.cmd](git, a.at)
        print(json.dumps(out, indent=1) if a.cmd != "check" else "\n".join(out) or "every version set is at least the one its changes call for")
        return 1 if a.cmd == "check" and out else 0
    except Problem as e:
        print(e, file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
