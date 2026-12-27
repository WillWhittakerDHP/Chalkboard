"""The execution that a path names: a saved run of a Bench trial (CascadeLab/cascadelab/trial.py), read from the
repository's main branch and compared with the files there now.

An application may name a run as what supplies a premise. That a file of this name exists says nothing about it, so
whoever reads the application is given what the run was of, what it decided, and whether that is still about the files that
stand: `current`, `stale` with what changed, `unchecked` with what this server cannot look up, or `unreadable`. Nothing
is executed, and nothing here says that a run supports the premise beside it: that is for the reader to judge.

What a run's file says is shown only where it names something: a verdict of the Bench, or an alternative, a demand and a
workload that the trial has. A changed file is named if main has it, and counted otherwise. As at the Bench, a run that did
not record what it loaded, or was made under other limits than its workload's, is never current.
"""
from __future__ import annotations

import hashlib
import json
import posixpath
import re
import subprocess

from . import core as C

RUN = re.compile(r"(?P<trial>(?:CascadeLab/trials|Research/Trials)/[^/]+)/runs/[^/]+\.json")
SCHEMAS = ("CASCADELAB-TRIAL-RUN-2", "CASCADELAB-TRIAL-RUN-1")
VERDICTS = {"pass", "fail", "error", "inconclusive", "not_comparable", "not_applicable", "not_independent"}
JUDGING = ("outcomes.py", "trial.py", "trial_driver.py", "sql/core.py")        # as trial.py lists them
TIMEOUT = 60                                                                    # its default
_TREES: dict = {}


def _sha(b):
    return hashlib.sha256(b).hexdigest()


def _digest(v):
    return _sha(json.dumps(v, sort_keys=True, separators=(",", ":")).encode())


class Tree:
    """main as it stands at one commit: its files' bytes, listed once."""

    def __init__(self, commit):
        self.files, self.below, self.known = {}, {}, {}
        for row in _git("ls-tree", "-r", "-z", commit).split(b"\0"):
            if row:
                meta, p = row.split(b"\t", 1)
                mode, _, blob = meta.split()
                p = p.decode("utf-8", "surrogateescape")
                self.files[p] = (mode, blob)
                while p:
                    p, _, name = p.rpartition("/")
                    self.below.setdefault(p, set()).add(name)

    def real(self, p):
        """Where a path leads through the links that main holds."""
        for _ in range(8):
            if self.files.get(p, (b"",))[0] != b"120000":
                return p
            p = posixpath.normpath(posixpath.join(posixpath.dirname(p), self.bytes(p).decode("utf-8", "surrogateescape")))
        return p

    def bytes(self, p):
        blob = self.files[p][1]
        if blob not in self.known:
            self.known[blob] = _git("cat-file", "blob", blob.decode())
        return self.known[blob]

    def text(self, p):
        return self.bytes(p).decode() if p in self.files else ""

    def has(self, p):
        return p in self.files or p in self.below

    def digest(self, p):
        """A path's digest as a run records it: a file's bytes, or a directory's names; None where main has neither."""
        p = self.real(p)
        if p in self.below:
            return _sha("\n".join(sorted(self.below[p] - {"__pycache__"})).encode("utf-8", "surrogateescape"))
        return _sha(self.bytes(p)) if p in self.files else None


def _git(*args):
    p = subprocess.run(["git", f"--git-dir={C.MIRROR}", "-c", f"safe.directory={C.MIRROR}", *args], capture_output=True, timeout=60,
                       env={"PATH": "/usr/bin:/bin", "HOME": str(C.STATE), "GIT_CONFIG_NOSYSTEM": "1", "GIT_TERMINAL_PROMPT": "0"})
    if p.returncode:
        raise ValueError("git")
    return p.stdout


def _main():
    commit = _git("rev-parse", "--verify", "refs/heads/main^{commit}").decode().strip()
    tree = _TREES.get(commit)
    if tree is None:
        tree = Tree(commit)
        _TREES.clear()
        _TREES[commit] = tree
    return tree


def named(v):
    """Whether this text has the form of a saved run's path."""
    return isinstance(v, str) and bool(RUN.fullmatch(v))


def resolve(path):
    """The run at this path and how it stands now; None where the path has another form."""
    m = RUN.fullmatch(path) if isinstance(path, str) else None
    if not m:
        return None
    try:
        main, trial = _main(), m["trial"]
        r, t = json.loads(main.text(path)), json.loads(main.text(f"{trial}/TRIAL.json"))
        if r["schema"] not in SCHEMAS or r["schema"] == SCHEMAS[0] and r["record_sha256"] != _digest({k: v for k, v in r.items() if k != "record_sha256"}):
            raise ValueError
        if r["verdict"] not in VERDICTS:
            raise ValueError
        out = {"trial": trial.rsplit("/", 1)[1], "verdict": r["verdict"]}
        if r["version"] in t["alternatives"].get(r["alternative"], {}).get("versions", {}):
            out["alternative"] = f"{r['alternative']}@{r['version']}"
        if r["demand"] in t["demands"]:
            out["demand"] = r["demand"]
        if r["workload"] in [*(t.get("workloads") or []), *(t.get("regressions") or [])]:
            out["workload"] = posixpath.basename(r["workload"]).removesuffix(".json")
        return {"state": "current", **out, **_standing(main, r, t, trial, "workload" in out)}
    except (ValueError, KeyError, TypeError, AttributeError, RecursionError, OSError, subprocess.SubprocessError):
        return {"state": "unreadable"}


def _standing(main, r, t, trial, listed):
    keys, changed, unchecked = r["keys"], [] if listed else ["workload"], []
    vd = t["alternatives"].get(r["alternative"], {}).get("versions", {}).get(r["version"])
    if vd is None or vd["file"] != r["files"]["alternative"]:
        changed.append("alternative")
    if t["reference"]["file"] != r["files"]["reference"]:
        changed.append("reference")
    if vd is not None and vd["demand"] != r["demand"] or any(t["demands"].get(n) != e for d in r["demand_text"] for n, e in d.items()):
        changed.append("demand")
    if vd is not None and keys.get("configuration") != _digest({x: vd.get(x) for x in ("environment", "depends_on", "source")}):
        changed.append("configuration")
    if keys["judging"] != _digest([main.digest(f"CascadeLab/cascadelab/{f}") for f in JUDGING]):
        changed.append("judging")
    if keys["support"] != _digest({n: main.digest(f"{trial}/{n}") for n in main.below.get(trial, ()) if n.endswith(".py")}):
        changed.append("support")
    if listed and keys["limits"] != _digest(json.loads(main.text(f"{trial}/{r['workload']}")).get("limits") or {}):
        changed.append("limits")
    if keys["timeout"] != TIMEOUT:
        changed.append("timeout")
    files = [(f"trial:{r['workload']}", keys["workload"]), (f"trial:{r['files']['alternative']}", keys["alternative"]),
             (f"trial:{r['files']['reference']}", keys["reference"])]
    if r.get("fixture"):
        files.append((f"repo:{r['fixture']['path']}", r["fixture"]["sha256"]))
    gaps, gone = 0, 0
    if r["schema"] != SCHEMAS[0] or not r.get("dependencies"):
        changed.append("dependencies")
    for role in (r.get("dependencies") or {}).values():
        files += role["files"].items()
        gaps += len(role["unobserved"])
        unchecked += role.get("declared") or {}
    for name, digest in files:
        head, _, rest = name.partition(":")
        if head == "source":
            continue                                    # of the commit that the version names, which `configuration` covers
        if head not in ("trial", "repo", "lab") or name.startswith("/"):
            unchecked.append(name)
            continue
        root = {"trial": trial, "repo": "", "lab": "CascadeLab"}[head]
        at = posixpath.join(root, rest) if rest not in ("", ".") else root
        if rest.startswith("/") or at and posixpath.normpath(at) != at:
            raise ValueError("no name that a run gives")
        if main.digest(at) != digest:
            if main.has(at):
                changed.append(name)
            else:
                gone += 1
    if changed or gone:
        state = {"state": "stale", "changed": sorted(set(changed)), **({"no_longer_there": gone} if gone else {})}
    else:
        state = {"state": "unchecked"} if unchecked else {}
    return {**state, **({"not_looked_up": len(set(unchecked))} if unchecked else {}),
            "coverage": "partial" if gaps or not r.get("dependencies") else "complete"}
