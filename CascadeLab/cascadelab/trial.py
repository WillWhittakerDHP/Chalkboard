"""The Bench: trials of competing, versioned working alternatives of one capability.

A trial is a directory holding TRIAL.json (schema CASCADELAB-TRIAL-1) and the files it names.  Maintained trials
live in `CascadeLab/trials/<capability>/`; an investigator's own in `Research/Trials/<capability>/` of a workspace.
`cascadelab trial list` finds both.  What a trial keeps is files that run and what they
returned.

TRIAL.json
  schema       "CASCADELAB-TRIAL-1"
  capability   name (the directory's name)
  title        one line
  demands      {id: {"statement", "lawful_inputs", "reads", "operations": [...], "continuations",
                     "query", "success": {"by": "equal" | "check" | "kind"}, "check"?: "file.py:function",
                     "precondition"?: name passed to the reference's lawful(),
                     "extends"?: another demand this one is stated relative to}}
               A demand's digest is the canonical JSON of its whole entry and of every demand it extends: change
               any word of them and every verdict recorded against the old text stops applying (`status` shows it
               as stale, never as pass).  Each run also keeps the demand text it was judged against.
  reference    {"file": "reference.py", "note"}         independent, explicit finite semantics: the same
               interface as a python alternative, plus optional lawful(precondition, state, op) -> bool
  alternatives {name: {"kind": text?,
                       "versions": {"1": {"file", "demand", "note"?, "inherits"?: "alt@v",
                                          "status"?: "active" | "retired", "failing"?}}}}
               A version may also have
                 "environment": {NAME: value}   the only variables it gets beside PATH, HOME and the locale: what
                                                configures it is written here, never inherited
                 "depends_on": [path, ...]      files or directories it uses out of sight (what another process reads)
                 "source": {"repository": URL, "commit": 40 hex, "checkout": NAME}
                                                an implementation kept elsewhere: $NAME is a clean checkout of exactly
                                                that commit, which the version's file finds in $TRIAL_SOURCE
               Version files are never edited once a run cites them: change one by `trial branch`, which copies
               it to a new version.  Rivals stay active side by side; `trial retire` names the failing run or
               witness that retires a version, and keeps the files and runs.
  workloads    [file, ...]       CASCADELAB-TRIAL-WORKLOAD-1: {"initial": ..., "ops": [[name, arg, ...], ...],
                                 "limits"?: {...}, "note"?}.  "initial" may be {"situation": PATH, "relation": R}
                                 to reuse a Lab fixture (e.g. a ToolBox or SQL example situation) by reference.
  regressions  [file, ...]       workloads that came back from a witness (`trial regress`)
  grounds      [{"id", "file", "declarations": [...], "assumptions": [...], "supports": ["alt@v", ...],
                 "recorded": {"sha256", "build"}}]
               Lean (or other) evidence SPECIFIC to an alternative: it may import the theory, the theory never
               imports it.  A Lean proof about a model of an updater does not verify the executable alternative.
  limits       what the trial's inputs and confinement cover

Each run (`trial run`) writes runs/<stamp>__<alt>@<v>__<workload>.json (CASCADELAB-TRIAL-RUN-2) with the digests of
everything it depended on: `keys` for what the trial names, and `dependencies` for what the alternative, the reference
and the check were seen to load (trial_driver.py, class Watch), with what could not be seen.  It also keeps what the
alternative was passed, every checkpoint's reference and raw outcome, the judgement, the first divergence and observed
costs.  A run is evidence about those exact files only.

Four questions, each answered by its own command and never by another's:
  status   do the files a verdict was reached on still stand?        reads the runs, executes nothing
  replay   does one saved run give the same outcomes again?          a replayed failure reproduces, and still fails
  verify   does the alternative conform now, here, on every workload? executes everything twice, keeps nothing
  grounds  does the Lean an alternative cites still stand?            about a model, never about the code
"""
import datetime
import functools
import hashlib
import json
import os
import platform
import re
import shutil
import sqlite3
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from . import LAB_ID, outcomes
from .trial_driver import file_digest

SCHEMA = "CASCADELAB-TRIAL-1"
RUN_SCHEMA = "CASCADELAB-TRIAL-RUN-2"
RUN_SCHEMAS = (RUN_SCHEMA, "CASCADELAB-TRIAL-RUN-1")     # a run of the first form has no observed dependencies: it can be replayed, never current
WORKLOAD_SCHEMA = "CASCADELAB-TRIAL-WORKLOAD-1"
WITNESS_SCHEMA = "CASCADELAB-TRIAL-WITNESS-1"
LAB = Path(__file__).resolve().parent.parent
DRIVER = Path(__file__).resolve().parent / "trial_driver.py"
ACCESS = {"passed_to_alternative": "initial and limits once (make), then each operation alone (apply), then the "
                                   "query name (observe); never the reference, the demand, the workload file or "
                                   "the source after loading",
          "enforced": ["what the runner passes (separate process, request on stdin, a scratch working directory, no "
                       "environment variable beside PATH, HOME, the locale and what the version declares)",
                       "wall-clock timeout per run (reported as a stopped outcome, never as an obstruction)",
                       "SQL alternatives: the Lab's SQLite authorizer (no ATTACH, PRAGMA, transaction control)"],
          "observed": ["the files the alternative opens, the directories it lists and the processes it starts; one "
                       "that opens the reference, a workload or a run is not judged as passing"],
          "assumed": ["the alternative does not evade that observation (it is not confined beyond the research "
                      "server's job sandbox)",
                      "search budgets in `limits` are honoured by the alternative itself"]}


class TrialError(ValueError):
    pass


# ------------------------------------------------------------------------------------------------ finding

def repo_root():
    """$CASCADELAB_REPO, else the nearest directory at or above the working directory that holds CascadeLab/
    (the repository root, where the `lab` tool runs), else the working directory."""
    if os.environ.get("CASCADELAB_REPO"):
        return Path(os.environ["CASCADELAB_REPO"])
    here = Path.cwd().resolve()
    for p in (here, *here.parents):
        if (p / "CascadeLab" / "cascadelab").is_dir():
            return p
    return here


def safe_name(name):
    if not name or "/" in name or "\\" in name or name.startswith(".") or name in ("..",):
        raise TrialError(f"{name!r}: a name, not a path")
    return name


def roots():
    r = repo_root()
    seen, out = set(), []
    for p in (LAB / "trials", r / "CascadeLab" / "trials", r / "Research" / "Trials"):
        if p.is_dir() and p.resolve() not in seen:
            seen.add(p.resolve())
            out.append(p)
    return out


def find(cap):
    p = Path(cap)
    if (p / "TRIAL.json").is_file():
        return p
    for root in roots():
        if (root / cap / "TRIAL.json").is_file():
            return root / cap
    raise TrialError(f"no trial {cap!r} (looked in {', '.join(map(str, roots())) or 'no trial roots'}); "
                     "`cascadelab trial list` shows them")


def load(cap):
    d = find(cap)
    t = json.loads((d / "TRIAL.json").read_text())
    if t.get("schema") != SCHEMA:
        raise TrialError(f"{d}/TRIAL.json: schema must be {SCHEMA}")
    for k in ("demands", "reference", "alternatives"):
        if not t.get(k):
            raise TrialError(f"{d}/TRIAL.json: needs {k}")
    for a, ad in t["alternatives"].items():
        for v, vd in (ad.get("versions") or {}).items():
            if vd.get("demand") not in t["demands"]:
                raise TrialError(f"{a}@{v}: unknown demand {vd.get('demand')!r}")
            if not (d / vd["file"]).is_file():
                raise TrialError(f"{a}@{v}: missing file {vd['file']}")
    return d, t


def save(d, t):
    (d / "TRIAL.json").write_text(json.dumps(t, indent=1, ensure_ascii=False) + "\n")


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def digest(obj):
    return hashlib.sha256(outcomes.canon(obj).encode()).hexdigest()


def listing():
    out = []
    for root in roots():
        for f in sorted(root.glob("*/TRIAL.json")):
            try:
                t = json.loads(f.read_text())
            except ValueError:
                continue
            alts = t.get("alternatives") or {}
            out.append({"capability": t.get("capability", f.parent.name), "title": t.get("title"),
                        "path": _rel(f.parent),
                        "demands": sorted(t.get("demands") or {}),
                        "active": sorted(f"{a}@{v}" for a, ad in alts.items()
                                         for v, vd in (ad.get("versions") or {}).items()
                                         if vd.get("status", "active") == "active"),
                        "retired": sorted(f"{a}@{v}" for a, ad in alts.items() for v, vd in
                                          (ad.get("versions") or {}).items()
                                          if vd.get("status") == "retired")})
    return out


def _rel(p):
    try:
        return str(Path(p).resolve().relative_to(repo_root().resolve()))
    except ValueError:
        return str(p)


# ------------------------------------------------------------------------------------------------ workloads

def load_workload(d, wfile):
    p = (d / wfile)
    w = json.loads(p.read_text())
    if w.get("schema") != WORKLOAD_SCHEMA:
        raise TrialError(f"{wfile}: schema must be {WORKLOAD_SCHEMA}")
    init = w.get("initial")
    fixture = None
    if isinstance(init, dict) and "situation" in init:     # a Lab fixture reused by reference
        sp = (p.parent / init["situation"]).resolve()
        rel = init.get("relation", "G")
        init_val = json.loads(sp.read_text())["relations"][rel]["rows"]
        fixture = {"path": _rel(sp), "relation": rel, "sha256": sha(sp)}
        w = dict(w, initial=init_val)
    return w, fixture


INHERITED = ("PATH", "HOME", "LANG", "LC_ALL", "LD_LIBRARY_PATH")


def _drive(path, req, timeout, env=None):
    """FILE's reply to a request, from its own process in a scratch directory of its own."""
    with tempfile.TemporaryDirectory(prefix="trial-") as scratch:
        full = {k: os.environ[k] for k in INHERITED if k in os.environ} | {"TMPDIR": scratch} | (env or {})
        try:
            p = subprocess.run([sys.executable, "-I", "-B", str(DRIVER), str(Path(path).resolve())], input=json.dumps(req),
                               capture_output=True, text=True, errors="backslashreplace", timeout=timeout, cwd=scratch, env=full)
        except subprocess.TimeoutExpired:
            return {"timeout": True}
    try:
        reply = json.loads(p.stdout) if p.stdout.strip() else {"error": p.stderr[-2000:] or "no reply"}
    except ValueError:
        return {"error": "unreadable reply: " + p.stdout[-500:]}
    if not isinstance(reply, dict) or not isinstance(reply.get("checkpoints", []), list):
        return {"error": "the driver's reply is not an object with a checkpoints list"}
    return reply


def _judged_by(path, req, timeout):
    """The reference's or the check's reply; it judges, so its own failure is the trial's, never a verdict."""
    r = _drive(path, req, timeout)
    if r.get("timeout") or r.get("error"):
        raise TrialError(f"{Path(path).name}: " + ("no answer within the timeout" if r.get("timeout") else r["error"]))
    return r


def reference_run(d, t, demand, w, timeout=60):
    """The reference's outcome at every checkpoint, whether the workload is lawful for the demand, why not, and what
    the reference was seen to load."""
    pre, ops = demand.get("precondition"), w.get("ops") or []
    r = _judged_by(d / t["reference"]["file"], {"initial": w["initial"], "limits": w.get("limits") or {}, "ops": ops,
                                               "query": demand["query"], **({"precondition": pre} if pre else {})}, timeout)
    i = r.get("unlawful")
    why = None if i is None else f"operation {i + 1} {list(ops[i])} violates the precondition {pre!r} (the first that does)"
    return r["checkpoints"], i is None, why, r["observed"]


def _checked(d, demand, cases, timeout):
    """The demand's check on each (input, witness), as a function for outcomes.judge, and what it was seen to load."""
    if not demand.get("check"):
        return None, None
    f, fn = demand["check"].split(":")
    r = _judged_by(d / f, {"check": fn, "cases": cases}, timeout)
    told = {outcomes.canon(c): a for c, a in zip(cases, r["answers"])}

    def check(given, value):
        a = told[outcomes.canon([given, value])]
        if "raised" in a:
            raise type(a["raised"][0], (Exception,), {})(a["raised"][1])
        return a["answer"]
    return check, r["observed"]


# ------------------------------------------------------------------------------------------------ dependencies

def _name(d, p, source=None):
    """A path as a run keeps it: trial:…, repo:… or source:… where it stands in one of these, else as it is."""
    for head, root in (("source", source), ("trial", d), ("repo", repo_root()), ("lab", LAB)):
        if root:
            for a, b in ((Path(p), Path(os.path.abspath(root))), (Path(p).resolve(), Path(root).resolve())):
                if a.is_relative_to(b):
                    return f"{head}:{a.relative_to(b).as_posix()}"
    return str(p)


def _at(d, name, source=None):
    head, _, rest = name.partition(":")
    root = {"trial": d, "repo": repo_root(), "lab": LAB, "source": source}.get(head)
    return Path(name) if name.startswith("/") else None if root is None else Path(root) / rest


def tree_digest(p):
    """A file's digest, or that of every file under a directory; None where there is neither."""
    p = Path(p)
    if not p.is_dir():
        return file_digest(p)
    return digest({f.relative_to(p).as_posix(): file_digest(f) for f in sorted(p.rglob("*"))
                   if f.is_file() and not {".git", "__pycache__"} & set(f.relative_to(p).parts)})


def _git(at, *args):
    try:
        p = subprocess.run(["git", "-C", str(at), *args], capture_output=True, text=True, timeout=30)
        return p.stdout if p.returncode == 0 else None
    except (OSError, subprocess.TimeoutExpired):
        return None


def _repository(url):
    """A repository's address without credentials, in one form."""
    url = re.sub(r"^git@([^:/]+):", r"https://\1/", (url or "").strip())
    url = re.sub(r"^(\w+://)[^/@]*@", r"\1", url)
    return url.removesuffix("/").removesuffix(".git") or None


def source_of(vd):
    """(directory, problem) of a version whose implementation is kept elsewhere: its checkout must be of the commit named."""
    src = vd.get("source")
    if not src:
        return None, None
    if not isinstance(src, dict) or not re.fullmatch(r"[0-9a-f]{40}", str(src.get("commit"))) \
            or not src.get("repository") or not re.fullmatch(r"[A-Z][A-Z0-9_]*", str(src.get("checkout"))):
        raise TrialError('source: {"repository": URL, "commit": 40 hex digits, "checkout": NAME of the variable that holds its path}')
    at = os.environ.get(src["checkout"])
    if not at or not Path(at).is_dir():
        return None, f"no checkout of {_repository(src['repository'])} at ${src['checkout']}"
    top, head = _git(at, "rev-parse", "--show-toplevel"), _git(at, "rev-parse", "HEAD")
    if not top or not head:
        return at, f"${src['checkout']} is no Git checkout"
    at = top.strip()
    origin = _repository(_git(at, "remote", "get-url", "origin"))
    if origin != _repository(src["repository"]):
        return at, f"${src['checkout']} is a checkout of {origin}, not of {_repository(src['repository'])}"
    if head.strip() != src["commit"]:
        return at, f"${src['checkout']} stands at {head.strip()}, not at {src['commit']}"
    if _git(at, "status", "--porcelain", "--ignored", "--untracked-files=all").strip():
        return at, f"${src['checkout']} holds files that are not that commit's"
    if any(r[0].islower() or r[0] == "S" for r in _git(at, "ls-files", "-v").splitlines()):
        return at, f"${src['checkout']} tells Git not to look at some of its files (assume-unchanged or skip-worktree)"
    return at, None


def dependencies(d, vd, seen, source=None):
    """What a run keeps of what was seen: per role, each file with its digest and what could not be followed."""
    out = {}
    for role, o in seen.items():
        if o is None:
            continue
        out[role] = {"files": dict(sorted((_name(d, p, source if role == "alternative" else None), h) for p, h in o["files"].items())),
                     "unobserved": o["unobserved"] + [f"{_name(d, p, source)} changed during the run" for p in o["changed_during_run"]]}
    for p in vd.get("depends_on") or []:
        at = d / p
        h = tree_digest(at)
        if h is None:
            raise TrialError(f"depends_on: no {p}")
        out["alternative"].setdefault("declared", {})[_name(d, os.path.abspath(at), source)] = h
    return out


def moved_since(d, deps, known):
    """The recorded dependencies whose content is no longer what was run. What stands in a pinned source is left out: the
    pin, a key of the run, says which commit it is. `known` keeps digests between calls."""
    out = set()
    for role in deps.values():
        for part, how in (("files", file_digest), ("declared", tree_digest)):
            for name, h in (role.get(part) or {}).items():
                if name.startswith("source:"):
                    continue
                if (part, name) not in known:
                    at = _at(d, name)
                    known[(part, name)] = how(at) if at else None
                if known[(part, name)] != h:
                    out.add(name)
    return sorted(out)


def independence(d, t, demand, wfile, deps):
    """What an alternative read that it is judged by, and what it shares with the reference."""
    judges = {t["reference"]["file"], "TRIAL.json", *(t.get("workloads") or []), *(t.get("regressions") or []), wfile}
    if demand.get("check"):
        judges.add(demand["check"].split(":")[0])
    private = {(d / f).resolve() for f in judges}
    for f in judges - {t["reference"]["file"], "TRIAL.json"}:
        if f.endswith(".json") and (d / f).is_file():
            _, fixture = load_workload(d, f)
            if fixture:
                private.add((repo_root() / fixture["path"]).resolve())
    mine = {n: _at(d, n) for n in deps["alternative"]["files"] if not n.startswith("source:")}
    kept = [(d / x).resolve() for x in ("runs", "witnesses")]
    read = [n for n, p in mine.items() if p and (p.resolve() in private or any(p.resolve().is_relative_to(k) for k in kept))]
    theirs = set(deps.get("reference", {}).get("files") or ()) | set(deps.get("check", {}).get("files") or ())
    return sorted(read), sorted(n for n in theirs & set(mine) if n not in read and mine[n] and mine[n].is_file())


# ------------------------------------------------------------------------------------------------ running

def versions_of(t, alt=None, include_retired=False):
    out = []
    for a, ad in t["alternatives"].items():
        if alt and a != alt.split("@")[0]:
            continue
        for v, vd in (ad.get("versions") or {}).items():
            if alt and "@" in alt and v != alt.split("@")[1]:
                continue
            retired = vd.get("status") == "retired"
            if retired and not include_retired and not (alt and "@" in alt):
                continue
            out.append((a, v, vd))
    if alt and not out:
        raise TrialError(f"no alternative {alt!r}")
    return out


def demand_chain(t, name):
    """A demand and every demand it `extends`, in order: a demand defined relative to another depends on its text."""
    out, seen = [], set()
    while name and name not in seen:
        if name not in t["demands"]:
            raise TrialError(f"unknown demand {name!r}")
        seen.add(name)
        out.append({name: t["demands"][name]})
        name = t["demands"][name].get("extends")
    return out


JUDGING = [Path(__file__).resolve().parent / f for f in ("outcomes.py", "trial.py", "trial_driver.py",
                                                         "sql/core.py")]


def keys_for(d, t, a, v, vd, wfile, fixture, limits=None, timeout=60):
    """Everything a verdict depends on.  `support` covers every .py at the trial's top level (the reference, the
    check and what they load); `judging` covers the Lab code that runs and judges (runner, driver, outcomes, the
    SQL authorizer); `limits` and `timeout` are the effective ones."""
    w, _ = load_workload(d, wfile)
    eff = dict(w.get("limits") or {}, **(limits or {}))
    k = {"demand": digest(demand_chain(t, vd["demand"])), "alternative": sha(d / vd["file"]),
         "reference": sha(d / t["reference"]["file"]), "workload": sha(d / wfile),
         "support": digest({p.name: sha(p) for p in sorted(d.glob("*.py"))}),
         "judging": digest([sha(p) for p in JUDGING]),
         "limits": digest(eff), "timeout": timeout,
         "configuration": digest({x: vd.get(x) for x in ("environment", "depends_on", "source")})}
    if fixture:
        k["fixture"] = fixture["sha256"]
    return k


def run_one(d, t, a, v, vd, wfile, timeout=60, limits=None, save_run=True):
    demand = t["demands"][vd["demand"]]
    w, fixture = load_workload(d, wfile)
    if limits is not None and not isinstance(limits, dict):
        raise TrialError("limits must be a JSON object")
    keys = keys_for(d, t, a, v, vd, wfile, fixture, limits, timeout)
    if limits:
        w = dict(w, limits=dict(w.get("limits") or {}, **limits))
    env = vd.get("environment") or {}
    if not isinstance(env, dict) or not all(isinstance(x, str) for kv in env.items() for x in kv):
        raise TrialError("environment: an object of text values")
    source, wrong = source_of(vd)
    if wrong:
        raise TrialError(f"{a}@{v}: {wrong}")
    ref_cps, lawful, why_not, ref_seen = reference_run(d, t, demand, w, timeout)
    rec = {"schema": RUN_SCHEMA, "capability": t["capability"], "alternative": a, "version": v,
           "demand": vd["demand"], "demand_text": demand_chain(t, vd["demand"]), "workload": wfile,
           "fixture": fixture, "keys": keys, "git_head": _git_head(d),
           "files": {"alternative": vd["file"], "reference": t["reference"]["file"]},
           **({"source": vd["source"]} if source else {}),
           "environment": runtime(), "access": ACCESS, "limits": w.get("limits") or {}, "timeout_s": timeout,
           "started": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}

    def unchanged():
        if keys_for(d, t, a, v, vd, wfile, fixture, limits, timeout) != keys:
            raise TrialError(f"{a}@{v} on {wfile}: the trial's files changed while it ran; nothing is recorded")
    ops = w.get("ops") or []
    rec["exercised"] = exercised(ref_cps, ops)
    if not lawful:
        unchanged()
        rec.update(applicable=False, why=why_not, verdict="not_applicable", checkpoints=[],
                   dependencies=dependencies(d, {}, {"alternative": {"files": {}, "unobserved": [], "changed_during_run": []},
                                                     "reference": ref_seen}))
        return _store(d, rec, save_run)
    req = {"initial": w["initial"], "limits": w.get("limits") or {}, "ops": ops, "query": demand["query"]}
    t0 = time.monotonic()
    before = _children_rss()
    reply = _drive(d / vd["file"], req, timeout, dict(env, **({"TRIAL_SOURCE": source} if source else {})))
    wall = time.monotonic() - t0
    got = [g if isinstance(g, dict) else {"kind": "error", "why": f"not an outcome object: {g!r}"[:300]}
           for g in reply.get("checkpoints") or []]
    for i in range(len(got), len(ref_cps)):        # checkpoints the alternative never reached
        got.append({"kind": "stopped", "reason": "timeout", "after_s": round(wall, 3)} if reply.get("timeout")
                   else {"kind": "error", "why": reply.get("error") or "no outcome"})
    given = [{"initial": w["initial"], "ops": ops[:i]} for i in range(len(ref_cps))]
    check, check_seen = _checked(d, demand, [[x, g["value"]] for x, g in zip(given, got)
                                             if g.get("kind") == "witness" and "value" in g], timeout)
    cps = []
    for i, (r, g) in enumerate(zip(ref_cps, got)):
        j = outcomes.judge(demand.get("success"), g, r, check, given[i])
        cps.append({"at": "initial" if i == 0 else f"op{i}", "op": None if i == 0 else ops[i - 1],
                    "reference": r, "got": g, **j})
    verdicts = [c["verdict"] for c in cps]
    overall = ("fail" if "fail" in verdicts else "error" if "error" in verdicts
               else "inconclusive" if "inconclusive" in verdicts
               else "not_comparable" if "not_comparable" in verdicts else "pass")
    first = next((c for c in cps if c["verdict"] in ("fail", "error")), None)
    seen = reply.get("observed") or {"files": {}, "changed_during_run": [], "unobserved": [
        "the process ended before it said what it had loaded"]}
    unchanged()
    deps = dependencies(d, vd, {"alternative": seen, "reference": ref_seen, "check": check_seen}, source)
    read, shared = independence(d, t, demand, wfile, deps)
    if read and overall == "pass":
        overall = "not_independent"
        rec["why"] = f"the alternative read what it is judged by: {', '.join(read)}"
    if _wrong := source_of(vd)[1]:
        raise TrialError(f"{a}@{v}: after the run, {_wrong}")
    rec.update(applicable=True, verdict=overall, checkpoints=cps, dependencies=deps, shared_with_reference=shared,
               first_divergence=None if not first else {
                   "checkpoint": first["at"], "index": cps.index(first),
                   "ops_prefix": ops[:cps.index(first)], "reference": first["reference"], "got": first["got"],
                   "why": first["why"]},
               error=reply.get("error"), traceback=reply.get("traceback"),
               costs={"observed": True, "wall_s": round(wall, 4), "children_max_rss_kb": max(_children_rss(), before),
                      "state_sizes": reply.get("sizes"),
                      "note": "observed on this machine for this workload; not a bound"})
    return _store(d, rec, save_run)


@functools.cache
def _startup():
    return _drive(DRIVER, {"startup": True}, 60).get("startup")


def runtime():
    """What a run stands on that is kept by version: `startup` is the digest of what this Python installation loads by itself."""
    return {"lab": LAB_ID, "python": platform.python_version(), "sqlite": sqlite3.sqlite_version, "startup": _startup()}


def exercised(cps, ops):
    """Per operation of a workload, how often it was asked for and how often the reference's answer changed with it. One
    that never changes an answer cannot tell an alternative that ignores it from one that does it."""
    out = {}
    for i, op in enumerate(ops):
        e = out.setdefault(op[0], {"asked": 0, "changed_the_answer": 0})
        e["asked"] += 1
        e["changed_the_answer"] += outcomes.canon(cps[i]) != outcomes.canon(cps[i + 1])
    return out


def _git_head(d):
    try:
        p = subprocess.run(["git", "-C", str(d), "rev-parse", "HEAD"], capture_output=True, text=True, timeout=10)
        dirty = subprocess.run(["git", "-C", str(d), "status", "--porcelain", "--", "."], capture_output=True,
                               text=True, timeout=10).stdout.strip()
        return {"commit": p.stdout.strip() or None, "trial_dir_uncommitted": bool(dirty)}
    except Exception:
        return None


def _children_rss():
    try:
        import resource
        return resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
    except Exception:
        return None


def _store(d, rec, save_run):
    if save_run:
        (d / "runs").mkdir(exist_ok=True)
        stamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
        name = f"{stamp}__{rec['alternative']}@{rec['version']}__{Path(rec['workload']).stem}.json"
        p = d / "runs" / name
        rec["record_sha256"] = digest(rec)
        part = p.with_name(f".{name}.part")          # whole or absent: a run that was cut off leaves no record
        part.write_text(json.dumps(rec, indent=1) + "\n")
        os.replace(part, p)
        rec["saved"] = _rel(p)
    return rec


def workloads_of(t, which=None):
    ws = list(t.get("workloads") or []) + list(t.get("regressions") or [])
    if which:
        sel = [w for w in ws if w == which or Path(w).stem == which]
        if not sel:
            raise TrialError(f"no workload {which!r}; the trial has {', '.join(Path(w).stem for w in ws)}")
        return sel
    return ws


def run(cap, alt=None, workload=None, timeout=60, limits=None, save_run=True):
    d, t = load(cap)
    out = []
    for a, v, vd in versions_of(t, alt):
        for wf in workloads_of(t, workload):
            r = run_one(d, t, a, v, vd, wf, timeout, limits, save_run)
            out.append({"alternative": f"{a}@{v}", "demand": vd["demand"], "workload": Path(wf).stem,
                        "verdict": r["verdict"], **_coverage(r), "first_divergence": r.get("first_divergence"),
                        "why": r.get("why"), "run": r.get("saved"),
                        "wall_s": (r.get("costs") or {}).get("wall_s")})
    return {"capability": t["capability"], "runs": out}


# ------------------------------------------------------------------------------------------------ status

def runs_of(d, unreadable=None):
    """The saved runs, oldest first. One that is cut short or no longer what was written counts for nothing, and is named
    in `unreadable`."""
    out = []
    for p in sorted((d / "runs").glob("*.json")) if (d / "runs").is_dir() else []:
        try:
            r = json.loads(p.read_text())
            if r.get("schema") == RUN_SCHEMA and r.get("record_sha256") != digest({k: x for k, x in r.items() if k != "record_sha256"}):
                raise ValueError
            out.append((p, r))
        except (ValueError, AttributeError, RecursionError):
            if unreadable is not None:
                unreadable.append(_rel(p))
    return out


def _coverage(r):
    """Whether everything a run depended on was seen, and if not, what was not."""
    deps = r.get("dependencies")
    if deps is None:
        return {"coverage": "partial", "unobserved": ["this run did not record what was loaded"]}
    gaps = [f"{role}: {x}" for role, o in deps.items() for x in o["unobserved"]]
    return {"coverage": "partial", "unobserved": gaps} if gaps else {"coverage": "complete"}


def status(cap):
    """For every version x workload: the verdict of the latest run whose keys and dependencies are the CURRENT files.
    A run against other files is reported as stale, with what changed; it never counts as current. Runs of the same files
    that decided differently are `inconsistent`. Nothing is executed: `verify` does that."""
    d, t = load(cap)
    unreadable, known, now = [], {}, runtime()
    runs = [r for _, r in runs_of(d, unreadable)]
    rows = []
    for a, v, vd in versions_of(t, include_retired=True):
        retired = vd.get("status") == "retired"
        for wf in workloads_of(t):
            w, fixture = load_workload(d, wf)
            cur = keys_for(d, t, a, v, vd, wf, fixture)          # the workload's own limits, default timeout
            mine = [r for r in runs if r.get("alternative") == a and r.get("version") == v
                    and r.get("workload") == wf]
            match = [r for r in mine if r.get("schema") == RUN_SCHEMA and r.get("keys") == cur
                     and not moved_since(d, r["dependencies"], known)]
            row = {"alternative": f"{a}@{v}", "demand": vd["demand"], "workload": Path(wf).stem,
                   "retired": retired}
            if match:
                last = match[-1]
                decided = {r["verdict"] for r in match} & {"pass", "fail"}
                row.update(verdict="inconsistent" if len(decided) > 1 else last["verdict"], run=last.get("started"), **_coverage(last))
                if also := sorted({r["verdict"] for r in match} - {row["verdict"]}):
                    row["also"] = also
                if last.get("shared_with_reference"):
                    row["shared_with_reference"] = last["shared_with_reference"]
                if last.get("environment") != now:
                    row["run_elsewhere"] = [k for k in now if last["environment"].get(k) != now[k]]
            elif mine:
                old = mine[-1].get("keys") or {}
                changed = sorted(k for k in set(cur) | set(old) if cur.get(k) != old.get(k))
                row.update(verdict="stale", was=mine[-1]["verdict"],
                           changed=changed + moved_since(d, mine[-1].get("dependencies") or {}, known))
            else:
                row.update(verdict="unrun")
            rows.append(row)
    return {"capability": t["capability"], "path": _rel(d), "status": rows, "grounds": grounds(cap)["grounds"],
            **({"here": now} if any("run_elsewhere" in r for r in rows) else {}),
            **({"unreadable_runs": unreadable} if unreadable else {}),
            "note": "whether the files each verdict was reached on still stand; `trial verify` says whether an "
                    "alternative conforms now"}


def verify(cap, alt=None, timeout=60):
    """Whether each version conforms now, here: every workload executed twice against the reference, whatever was saved.
      conforms       every workload it applies to passed, both times alike, and every operation of the demand changed an answer
      fails          one did not
      undetermined   neither, with what is missing: no pass that decides, outcomes that differ between two executions,
                     an operation no workload tells from doing nothing
    `coverage` says whether what it depends on was all seen. This is about these workloads; a proof is another thing, and
    whether an application's premises hold a third."""
    d, t = load(cap)
    out = []
    for a, v, vd in versions_of(t, alt):
        rows, told, missing = [], {}, []
        for wf in workloads_of(t):
            one, two = (run_one(d, t, a, v, vd, wf, timeout, save_run=False) for _ in range(2))
            same = [outcomes.canon(c["got"]) for c in one["checkpoints"]] == [outcomes.canon(c["got"]) for c in two["checkpoints"]] \
                and one["dependencies"] == two["dependencies"]
            rows.append({"workload": Path(wf).stem, "verdict": one["verdict"] if one["verdict"] == two["verdict"] else "inconsistent",
                         **_coverage(one), **({} if same else {"repeats": False}), **({"why": one["why"]} if one.get("why") else {})})
            if one["applicable"]:
                for op, e in one["exercised"].items():
                    told[op] = told.get(op, 0) + e["changed_the_answer"]
        kinds = {r["verdict"] for r in rows}
        if "pass" not in kinds:
            missing.append("no workload it applies to passed")
        missing += [f"{r['workload']}: {r['verdict']}" for r in rows if r["verdict"] not in ("pass", "not_applicable", "fail", "error")]
        missing += [f"{r['workload']}: two executions differed" for r in rows if r.get("repeats") is False]
        missing += [f"{op}: in no workload does it change the answer, so doing nothing would pass as well"
                    for op in t["demands"][vd["demand"]].get("operations") or [] if not told.get(op)]
        out.append({"alternative": f"{a}@{v}", "demand": vd["demand"],
                    "conformance": "fails" if kinds & {"fail", "error"} else "undetermined" if missing else "conforms",
                    **({"missing": missing} if missing else {}),
                    "coverage": "partial" if any(r["coverage"] == "partial" for r in rows) else "complete", "workloads": rows})
    return {"capability": t["capability"], "verified": out, "environment": runtime(),
            "note": "on these workloads, against this reference; nothing was saved"}


def show(cap):
    """The manifest, each alternative's versions and status, and the evidence: runs, witnesses, regressions, grounds."""
    d, t = load(cap)
    st = status(cap)
    wit = sorted(_rel(p) for p in (d / "witnesses").glob("*.json")) if (d / "witnesses").is_dir() else []
    return {"capability": t["capability"], "title": t.get("title"), "path": _rel(d),
            "demands": t["demands"], "reference": t["reference"],
            "alternatives": {a: {"active_versions": [v for v, vd in ad["versions"].items()
                                                     if vd.get("status", "active") == "active"],
                                 "kind": ad.get("kind"),
                                 "versions": {v: {k: vd.get(k) for k in ("file", "demand", "note", "inherits",
                                                                         "status", "failing") if vd.get(k)}
                                              for v, vd in ad["versions"].items()}}
                             for a, ad in t["alternatives"].items()},
            "workloads": t.get("workloads"), "regressions": t.get("regressions"), "witnesses": wit,
            "runs": len(runs_of(d)), "status": st["status"], "grounds": st["grounds"],
            "limits": t.get("limits")}


def search(term):
    term = term.lower()
    hits = []
    for root in roots():
        for f in root.glob("*/**/*.json"):
            if "runs" in f.parts:
                continue
            txt = f.read_text(errors="replace")
            if term in txt.lower():
                hits.append(_rel(f))
    for root in roots():                       # runs: match on the file name (alternative, version, workload)
        for f in root.glob("*/runs/*.json"):
            if term in f.name.lower():
                hits.append(_rel(f))
    return {"term": term, "hits": sorted(set(hits))}


# ------------------------------------------------------------------------------------------------ lineage

def branch(cap, src, as_name=None, demand=None):
    d, t = load(cap)
    if "@" not in src:
        raise TrialError("branch names a version: ALT@V")
    a, v = src.split("@")
    vd = t["alternatives"].get(a, {}).get("versions", {}).get(v)
    if not vd:
        raise TrialError(f"no {src}")
    na = as_name or a
    if demand and demand not in t["demands"]:
        raise TrialError(f"unknown demand {demand!r}")
    ad = t["alternatives"].setdefault(na, {"versions": {}})
    nv = str(max([int(x) for x in ad["versions"]] or [0]) + 1)
    src_file = d / vd["file"]
    suffix = "".join(src_file.suffixes)
    dst = Path("alternatives") / na / f"v{nv}{suffix}"
    (d / dst).parent.mkdir(parents=True, exist_ok=True)
    shutil.copyfile(src_file, d / dst)
    ad["versions"][nv] = {"file": str(dst), "demand": demand or vd["demand"], "inherits": src}
    save(d, t)
    return {"created": f"{na}@{nv}", "file": _rel(d / dst), "inherits": src, "demand": ad["versions"][nv]["demand"],
            "note": "the new version has no verdict until it is run; its parent's runs stay with the parent"}


def retire(cap, target, failing):
    """Retire a version, ALT@V, on a failing run or witness of this trial against it."""
    d, t = load(cap)
    a, _, v = target.partition("@")
    entry = t["alternatives"].get(a, {}).get("versions", {}).get(v)
    if entry is None:
        raise TrialError(f"no version {target!r}: name one as ALT@V")
    p = Path(failing or "").resolve()
    if p.suffix != ".json" or not p.is_file() or not p.is_relative_to(d.resolve()):
        raise TrialError("retiring names a failing run or witness file of this trial")
    ev = json.loads(p.read_text())
    if ev.get("schema") == WITNESS_SCHEMA:
        against, fails = ev["alternative"], True
    elif ev.get("schema") in RUN_SCHEMAS:
        against, fails = f"{ev['alternative']}@{ev['version']}", ev["verdict"] in ("fail", "error")
    else:
        against, fails = None, False
    if not fails or against != target:
        raise TrialError(f"{failing} records no failure of {target}")
    entry.update(status="retired", failing=str(p.relative_to(d.resolve())))
    save(d, t)
    return {"retired": target, "failing": entry["failing"], "note": "files and runs are kept; "
                                                         f"`trial run --alt {target}` still replays it"}


def replay(run_path):
    """Re-run a saved run from its own record and say whether the outcomes are the same.  The run's files must
    still have the recorded digests (old versions are separate files, so they do).  Exit 0 says that the record
    reproduces, a recorded failure too: whether the alternative conforms is `verdict_now` here and `verify` for all of it."""
    p = Path(run_path)
    r = json.loads(p.read_text())
    if r.get("schema") not in RUN_SCHEMAS:
        raise TrialError(f"{run_path}: not a trial run")
    if r["schema"] == RUN_SCHEMA and r.get("record_sha256") != digest({k: v for k, v in r.items() if k != "record_sha256"}):
        raise TrialError(f"{run_path}: not what was written when it ran")
    d = p.resolve().parent.parent
    t = json.loads((d / "TRIAL.json").read_text())
    vd = t["alternatives"][r["alternative"]]["versions"][r["version"]]
    w, fixture = load_workload(d, r["workload"])
    w0, _ = load_workload(d, r["workload"])
    over = {k: v for k, v in (r.get("limits") or {}).items() if (w0.get("limits") or {}).get(k) != v}
    cur = keys_for(d, t, r["alternative"], r["version"], vd, r["workload"], fixture, over or None,
                   r.get("timeout_s", 60))
    changed = sorted(k for k in set(cur) | set(r["keys"]) if cur.get(k) != r["keys"].get(k)
                     and (k != "configuration" or r["schema"] == RUN_SCHEMA or any(vd.get(x) for x in ("environment", "depends_on", "source"))))
    changed += moved_since(d, r.get("dependencies") or {}, {})
    if set(changed) - {"judging"}:
        return {"replayed": False, "why": f"recorded inputs changed since the run: {changed}; the old run stands "
                                         "as evidence about the old files. To rerun it, check out its commit "
                                         "(`git_head`) in a workspace (workspace_create base=<commit>) and replay "
                                         "there",
                "changed": changed, "git_head": r.get("git_head"),
                "demand_then": r.get("demand_text"), "demand_now": demand_chain(t, vd["demand"])}, 1
    again = run_one(d, t, r["alternative"], r["version"], vd, r["workload"], r.get("timeout_s", 60),
                    over or None, save_run=False)
    same = [outcomes.canon(c["got"]) for c in again.get("checkpoints", [])] == \
           [outcomes.canon(c["got"]) for c in r.get("checkpoints", [])] and (
               again["verdict"] == r["verdict"] or "judging" in changed)
    env_now = again.get("environment") or {}
    env_diff = {k: [(r.get("environment") or {}).get(k), env_now.get(k)] for k in env_now
                if (r.get("environment") or {}).get(k) != env_now.get(k)}
    return {"replayed": True, "same_outcomes": same, "verdict_then": r["verdict"], "verdict_now": again["verdict"],
            "conforms_on_this_workload": again["verdict"] == "pass", "changed_keys": changed, **_coverage(again),
            "environment_differs": env_diff,
            **({} if "dependencies" in r else {"not_ruled_out": "a change in what the alternative loads: this run did not record it"}),
            "note": "environment differences (Python, SQLite, Lab) are reported, not part of the keys"
            if env_diff else None}, 0 if same else 1


# ------------------------------------------------------------------------------------------------ witnesses

def witness(run_path, minimize=True, out=None, timeout=30):
    """Turn a failing run into a minimal standalone witness: the smallest initial state and operation prefix (by
    greedy removal) on which the alternative still diverges from the reference, with both outcomes and the
    disputed promise (the demand's text)."""
    p = Path(run_path)
    r = json.loads(p.read_text())
    if not r.get("first_divergence"):
        raise TrialError("this run has no divergence")
    d = p.resolve().parent.parent
    t = json.loads((d / "TRIAL.json").read_text())
    vd = t["alternatives"][r["alternative"]]["versions"][r["version"]]
    w, _ = load_workload(d, r["workload"])
    init = w["initial"]
    ops = list(r["first_divergence"]["ops_prefix"])
    want_verdict = next((c["verdict"] for c in r["checkpoints"] if c["at"] == r["first_divergence"]["checkpoint"]),
                        "fail")
    tmp = d / "witnesses" / ".probe.json"
    tmp.parent.mkdir(exist_ok=True)

    def diverges(i_, o_):
        tmp.write_text(json.dumps({"schema": WORKLOAD_SCHEMA, "initial": i_, "ops": o_,
                                   "limits": w.get("limits") or {}}))
        rr = run_one(d, t, r["alternative"], r["version"], vd, str(tmp.relative_to(d)), timeout, save_run=False)
        fd = rr.get("first_divergence") or {}
        same = next((c["verdict"] for c in rr.get("checkpoints") or [] if c["at"] == fd.get("checkpoint")), None)
        return same == want_verdict, rr                 # the same kind of divergence, not any failure
    try:
        ok, last = diverges(init, ops)
        if not ok:
            raise TrialError("the divergence does not reproduce")
        if minimize:
            changed = True
            while changed:
                changed = False
                for k in range(len(ops)):
                    o2 = ops[:k] + ops[k + 1:]
                    hit, rr = diverges(init, o2)
                    if hit:
                        ops, last, changed = o2, rr, True
                        break
                if changed:
                    continue
                for k in range(len(init) if isinstance(init, list) else 0):   # only list initials shrink
                    i2 = init[:k] + init[k + 1:]
                    hit, rr = diverges(i2, ops)
                    if hit:
                        init, last, changed = i2, rr, True
                        break
    finally:
        tmp.unlink(missing_ok=True)
    demand = t["demands"][vd["demand"]]
    wit = {"schema": WITNESS_SCHEMA, "capability": t["capability"], "alternative": f"{r['alternative']}@{r['version']}",
           "from_run": _rel(p), "demand": vd["demand"],
           "disputed_promise": {k: demand.get(k) for k in ("statement", "lawful_inputs", "reads", "continuations",
                                                           "success")},
           "workload": {"schema": WORKLOAD_SCHEMA, "initial": init, "ops": ops, "limits": w.get("limits") or {},
                        "note": f"minimal witness against {r['alternative']}@{r['version']}"},
           "divergence": last["first_divergence"], "minimized": minimize}
    name = out or (d / "witnesses" / f"{r['alternative']}@{r['version']}__{Path(r['workload']).stem}.json")
    Path(name).write_text(json.dumps(wit, indent=1) + "\n")
    return dict(wit, saved=_rel(name))


def regress(cap, witness_path, name=None):
    """Bring a witness back as a regression workload of the trial: every version is then run on it."""
    d, t = load(cap)
    wit = json.loads(Path(witness_path).read_text())
    if wit.get("schema") != WITNESS_SCHEMA:
        raise TrialError("not a trial witness")
    nm = safe_name(name or Path(witness_path).stem.replace("@", "-v"))
    dst = Path("regressions") / f"{nm}.json"
    (d / dst).parent.mkdir(exist_ok=True)
    (d / dst).write_text(json.dumps(dict(wit["workload"], origin={"witness": _rel(Path(witness_path)),
                                                                   "alternative": wit["alternative"]}),
                                    indent=1) + "\n")
    if str(dst) not in (t.get("regressions") or []):
        t.setdefault("regressions", []).append(str(dst))
    save(d, t)
    return {"regression": str(dst), "note": "`trial run` now includes it for every active version"}


# ------------------------------------------------------------------------------------------------ grounds

def _imported(f):
    """The repository's own Lean modules a file rests on, through every import, with their digests. The foundation and
    Mathlib are the build's."""
    out, todo = {}, [Path(f)]
    while todo:
        at = todo.pop()
        for m in re.findall(r"(?m)^(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»']+)", at.read_text() if at.is_file() else ""):
            if m in out or m.split(".")[0] not in ("CascadeMemory", "CascadeLab", "Research"):
                continue
            p = repo_root() / (m.replace("«", "").replace("»", "").replace(".", "/") + ".lean")
            out[m] = file_digest(p)
            todo.append(p)
    return out


def _build_id():
    try:
        from . import foundation
        f = foundation.current()
        return f"{f['id']}+lean{f.get('lean_version')} (build key {str(f.get('build_key'))[:16]})"
    except BaseException:
        return None


def grounds(cap, check=False, accept=None):
    """Each ground's recorded digest and build against the current ones.  The alternatives a changed ground
    supported are listed for review.  --check runs Lean on it (cascadelab lean) and keeps the receipt under grounds/receipts/."""
    d, t = load(cap)
    build = _build_id()
    out = []
    for g in t.get("grounds") or []:
        f = d / g["file"]
        modules = _imported(f)
        cur = {"sha256": sha(f) if f.is_file() else None, "build": build, **({"imports": digest(modules)} if modules else {})}
        rec = g.get("recorded") or {}
        changed = [k for k in ("sha256", "build") if rec.get(k) != cur[k] or cur[k] is None]    # what is unknown is not current
        if rec.get("imports") != cur.get("imports") or None in modules.values():
            changed.append("imports")
        row = {"id": g["id"], "file": g["file"], "declarations": g.get("declarations"),
               "assumptions": g.get("assumptions"), "supports": g.get("supports"),
               "state": "current" if not changed else "changed", "changed": changed,
               "recorded": rec, "now": cur}
        if changed:
            row["review"] = {"affected": g.get("supports"),
                             "note": "the supported versions' grounds changed; their earlier evidence stays as "
                                     "recorded, and nothing they claim from this ground is current until "
                                     "the ground is re-checked and accepted"}
        if check:
            from .lean import client
            res = client.run_lean(str(f), timeout=900, verify=True)
            rc = {k: res.get(k) for k in ("exec_class", "exit", "errors", "axioms", "axiom_status", "wall_s", "lab")}
            rc.update(file=g["file"], sha256=cur["sha256"], build=build,
                      at=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
            (d / "grounds" / "receipts").mkdir(parents=True, exist_ok=True)
            rp = d / "grounds" / "receipts" / f"{g['id']}-{cur['sha256'][:12]}.json"
            rp.write_text(json.dumps(rc, indent=1) + "\n")
            row["check"] = dict(rc, receipt=_rel(rp))
        if accept == g["id"]:
            if not check:
                raise TrialError("accepting a ground needs --check in the same call")
            st = row["check"].get("axiom_status") or {}
            unproved = [x for x in g.get("declarations") or [] if st.get(x) != "kernel_checked"]
            if build is None or None in modules.values():
                raise TrialError(f"{g['id']}: " + ("the build it was checked on is unknown" if build is None else
                                                   f"no module {', '.join(m for m, h in modules.items() if h is None)}") + "; not accepted")
            if row["check"]["exec_class"] != "ok" or unproved:
                raise TrialError(f"{g['id']}: the Lean check did not pass (not kernel-checked without sorry: "
                                 f"{unproved or row['check']['exec_class']}); not accepted")
            g["recorded"] = cur
            row.update(state="current")
        out.append(row)
    if accept:
        save(d, t)
    return {"capability": t["capability"], "grounds": out}


# ------------------------------------------------------------------------------------------------ scaffold

def new(name, where=None):
    root = Path(where) if where else repo_root() / "Research" / "Trials"
    d = root / safe_name(name)
    if d.exists():
        raise TrialError(f"{d} exists")
    (d / "alternatives" / "first").mkdir(parents=True)
    (d / "workloads").mkdir()
    (d / "reference.py").write_text(
        '"""Reference: explicit, obviously correct finite semantics.  Same interface as a python alternative."""\n\n'
        "def make(initial, limits):\n    return initial\n\n\ndef apply(state, op):\n    return state\n\n\n"
        'def observe(state, query):\n    return {"kind": "determination", "value": state}\n')
    shutil.copyfile(d / "reference.py", d / "alternatives" / "first" / "v1.py")
    (d / "workloads" / "w1.json").write_text(json.dumps({"schema": WORKLOAD_SCHEMA, "initial": [], "ops": []}) + "\n")
    save(d, {"schema": SCHEMA, "capability": name, "title": "",
             "demands": {"main": {"statement": "", "lawful_inputs": "", "reads": "", "operations": [],
                                  "continuations": "", "query": "q", "success": {"by": "equal"}}},
             "reference": {"file": "reference.py", "note": ""},
             "alternatives": {"first": {"versions": {"1": {"file": "alternatives/first/v1.py",
                                                                               "demand": "main"}}}},
             "workloads": ["workloads/w1.json"], "regressions": [], "grounds": [],
             "limits": ""})
    return {"created": _rel(d), "next": f"edit {_rel(d)}/TRIAL.json, reference.py and alternatives/, then "
                                        f"`cascadelab trial run {name}`"}
