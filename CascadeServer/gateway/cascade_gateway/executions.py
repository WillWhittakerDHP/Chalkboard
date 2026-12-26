"""The execution that a path names: a saved run of a Bench trial (CascadeLab/cascadelab/trial.py), read from the
repository's main branch and compared with the files there now.

An application may name a run as what supplies a premise. That a file of this name exists says nothing about it, so
whoever reads the application is given what the run was of, what it decided, and whether that is still about the files that
stand: `current`, `stale` with what changed, `unchecked` with what this server cannot look up, or `unreadable`. Nothing
is executed, and nothing here says that a run supports the premise beside it: that is for the reader to judge.
"""
from __future__ import annotations

import hashlib
import json
import posixpath
import re

from . import stated as ST

RUN = re.compile(r"(?P<trial>(?:CascadeLab/trials|Research/Trials)/[^/]+)/runs/[^/]+\.json")
SCHEMAS = ("CASCADELAB-TRIAL-RUN-2", "CASCADELAB-TRIAL-RUN-1")
JUDGING = ("outcomes.py", "trial.py", "trial_driver.py", "sql/core.py")        # as trial.py lists them


def _sha(v):
    return hashlib.sha256(v.encode()).hexdigest()


def _digest(v):
    return _sha(json.dumps(v, sort_keys=True, separators=(",", ":")))


def _kind(p):
    """What main holds at a path: "blob", "tree" or None."""
    row = ST._mirror("ls-tree", "refs/heads/main", "--", p).split(None, 2)
    return row[1] if len(row) == 3 else None


def _text(p):
    return ST._mirror("cat-file", "blob", f"refs/heads/main:{p}") if _kind(p) == "blob" else None


def _now(p):
    """A path's digest as a run records it: a file's bytes, or a directory's names."""
    if _kind(p) == "tree":
        names = ST._mirror("ls-tree", "-z", "--name-only", f"refs/heads/main:{p}").split("\0")
        return _sha("\n".join(sorted(n for n in names if n and n != "__pycache__")))
    t = _text(p)
    return None if t is None else _sha(t)


def named(v):
    """Whether this text has the form of a saved run's path."""
    return isinstance(v, str) and bool(RUN.fullmatch(v))


def resolve(path):
    """The run at this path and how it stands now; None where the path has another form."""
    m = RUN.fullmatch(path) if isinstance(path, str) else None
    if not m:
        return None
    try:
        r, trial = json.loads(_text(path) or ""), m["trial"]
        t = json.loads(_text(f"{trial}/TRIAL.json") or "")
        if r["schema"] not in SCHEMAS or r["schema"] == SCHEMAS[0] and r["record_sha256"] != _digest({k: v for k, v in r.items() if k != "record_sha256"}):
            raise ValueError
        out = {"trial": trial.rsplit("/", 1)[1], "alternative": f"{r['alternative']}@{r['version']}", "demand": r["demand"],
               "workload": posixpath.basename(r["workload"]).removesuffix(".json"), "verdict": r["verdict"]}
        return {"state": "current", **out, **_standing(r, t, trial)}
    except (ValueError, KeyError, TypeError, AttributeError):
        return {"state": "unreadable"}


def _standing(r, t, trial):
    keys, changed, unchecked = r["keys"], [], []
    vd = t["alternatives"].get(r["alternative"], {}).get("versions", {}).get(r["version"])
    if vd is None or vd["file"] != r["files"]["alternative"] or t["reference"]["file"] != r["files"]["reference"]:
        changed.append("alternative" if vd is None or vd["file"] != r["files"]["alternative"] else "reference")
    if vd is not None and vd["demand"] != r["demand"] or any(t["demands"].get(n) != e for d in r["demand_text"] for n, e in d.items()):
        changed.append("demand")
    if vd is not None and keys.get("configuration", _digest({x: None for x in ("environment", "depends_on", "source")})) \
            != _digest({x: vd.get(x) for x in ("environment", "depends_on", "source")}):
        changed.append("configuration")
    if keys["judging"] != _digest([_now(f"CascadeLab/cascadelab/{f}") for f in JUDGING]):
        changed.append("judging")
    files = {f"trial:{r['workload']}": keys["workload"], f"trial:{r['files']['alternative']}": keys["alternative"],
             f"trial:{r['files']['reference']}": keys["reference"]}
    if r.get("fixture"):
        files[f"repo:{r['fixture']['path']}"] = r["fixture"]["sha256"]
    gaps = [] if r.get("dependencies") else ["what it loaded was not recorded"]
    for role in (r.get("dependencies") or {}).values():
        files |= role["files"]
        gaps += role["unobserved"]
        unchecked += [n for n in role.get("declared") or {}]
    for name, digest in files.items():
        head, _, rest = name.partition(":")
        root = {"trial": trial, "repo": "", "lab": "CascadeLab"}.get(head)
        if head == "source":
            continue                                    # of the commit that the version names, which `configuration` covers
        if root is None or name.startswith("/"):
            unchecked.append(name)
        elif _now(posixpath.normpath(posixpath.join(root, rest))) != digest:
            changed.append(name)
    return {**({"state": "stale", "changed": sorted(set(changed))} if changed else {"state": "unchecked"} if unchecked else {}),
            **({"not_looked_up": len(set(unchecked))} if unchecked else {}), "coverage": "partial" if gaps else "complete"}
