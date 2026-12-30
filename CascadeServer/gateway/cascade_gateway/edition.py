"""The served corpus edition: one coherent set of everything generated from the corpus.

`cascade-corpus-refresh` (config/corpus.json) writes, and this module only reads:

    shared/corpus/current        -> editions/<key>/{index/, population/, EDITION.json}
    shared/corpus/wanted.json    the edition the corpus head, tools, settings and foundation build call for now
    shared/corpus/refresh.json   the last run: running | ok | failed | deferred, with its stage and first error

Every reader of a generated artifact asks here for its directory and its stamp, so an answer and `lab_status` say the
same thing: the corpus revision and foundation build it was generated from, when, whether it is `current` and, when
it is not, why. A failed or deferred refresh leaves the served edition in place; nothing is read from a partial one.
"""
from __future__ import annotations

import contextvars
import hashlib
import json
import os
import time
from pathlib import Path

from . import core as C

SCHEMA = "CASCADE-CORPUS-EDITION-1"
_CACHE: dict = {}
PIN: contextvars.ContextVar = contextvars.ContextVar("cascade_corpus_pin", default=None)     # trials.py: a commit, per call
SNAP: contextvars.ContextVar = contextvars.ContextVar("cascade_corpus_snapshot", default=None)  # bind(): one call's edition


def home() -> Path:
    return Path(os.environ.get("CASCADE_CORPUS_DIR") or (C.ROOT / "shared/corpus"))


def _identity(path):
    st = path.stat()
    return (st.st_ino, st.st_mtime_ns, st.st_size), st.st_mtime_ns


def _read(path):
    """A JSON object, parsed once per file identity; None when absent or unreadable. A file changed in the two seconds
    before this read began is parsed and neither answered from an earlier parse nor kept: written again in place at the
    same size within one tick of the clock, it would have the identity of what it replaced. An earlier parse is dropped
    as soon as the identity is another, and a parse is kept only if the identity is the same after the read as before."""
    name, began = str(path), time.time_ns()
    try:
        key, changed = _identity(path)
    except OSError:
        _CACHE.pop(name, None)
        return None
    recent = began - changed < 2_000_000_000
    hit = _CACHE.get(name)
    if hit and (recent or hit[0] != key):
        del _CACHE[name]
        hit = None
    if hit:
        return hit[1]
    try:
        doc = json.loads(path.read_text(encoding="utf-8"))
        same = _identity(path)[0] == key
    except (OSError, ValueError):
        return None
    if recent or not same:
        return doc
    if len(_CACHE) > 32:
        _CACHE.clear()
    _CACHE[name] = (key, doc)
    return doc


def bind():
    """Resolve the served edition for the call that begins (trials.gate, before every tool). Everything the call reads,
    and what signs its answer, is then of that one edition as it was named then, whatever is published, renamed or
    removed while the call runs: the next call sees the next one. Outside a call nothing is bound, and each look reads."""
    SNAP.set((_resolve(),))


def served():
    """(directory, EDITION.json) of the served edition, or (None, None). The directory is the edition's own, not the
    `current` link, so what is read from it stays one edition while the link moves. In a call that belongs to a
    commission working on one corpus revision, it is that revision's edition or nothing. Within one call it is the
    edition the call began with (`bind`)."""
    got = SNAP.get()
    return got[0] if got else _resolve()


def _resolve():
    if PIN.get():
        row = (_read(home() / "pinned.json") or {}).get(PIN.get()) or {}
        d = home() / "editions" / str(row.get("edition") or "none")
        doc = _read(d / "EDITION.json") if row.get("state") == "ok" else None
        return (d, doc) if isinstance(doc, dict) and doc.get("schema") == SCHEMA else (None, None)
    try:
        d = (home() / "current").resolve(strict=True)
    except (OSError, RuntimeError):
        return None, None
    doc = _read(d / "EDITION.json")
    if not isinstance(doc, dict) or doc.get("schema") != SCHEMA:
        return None, None
    return d, doc


def key():
    d, _ = served()
    return d.name if d else None


def _why_not(run, wanted):
    """What the refresh is doing about an edition that is not the wanted one."""
    state = (run or {}).get("state")
    if not run or (wanted and (run.get("wanted") or {}).get("edition") not in (None, wanted.get("key"))):
        return "a refresh is due"
    if state == "running":
        return f"a refresh is running (stage {run.get('stage')}, started {run.get('started_at')})"
    if state == "failed":
        first = next((ln for ln in (run.get("error") or "").splitlines() if ln.strip()), "no message")
        return f"the last refresh ({run.get('ended_at')}) failed: {first[:300]}"
    if state == "deferred":
        return f"the refresh was deferred: {run.get('why')}"
    return "a refresh is due"


def refresh_state():
    """What the refresh is doing about whatever is not current, in a clause."""
    return _why_not(_read(home() / "refresh.json"), _read(home() / "wanted.json"))


def generator(doc):
    """One digest of the programs and settings that made an edition's artifacts: with the revision and the build, all its views depend on."""
    made = {s: {k: r.get(k) for k in ("code", "config")} for s, r in (doc.get("stages") or {}).items()}
    return hashlib.sha256(json.dumps(made, sort_keys=True).encode()).hexdigest()[:16] if made else None


def stamp(build_id=None, of=None):
    """Revision, build, generation time and currency of the served edition. `build_id`: the active foundation build.
    `of`: what served() gave when an answer was read, for an answer that is given later: the stamp is then of the
    edition the answer came from, whatever is served by now."""
    d, doc = of or served()
    if PIN.get():
        row = (_read(home() / "pinned.json") or {}).get(PIN.get()) or {}
        if d is None:
            return {"state": "absent", "current": False, "revision": PIN.get(), "pinned": True,
                    "why": f"this commission works on corpus revision {PIN.get()[:12]}, and its edition "
                           + (f"could not be made: {str(row.get('error'))[:400]}" if row.get("state") == "failed" else
                              "is not on the server yet; the refresh job makes it")
                           + ". The production corpus is not read in its place"}
        why = [] if not build_id or doc.get("foundation_build") == build_id else \
            [f"it was made on foundation build {doc.get('foundation_build')}, not the active {build_id}"]
        return {"state": "served", "edition": d.name, "revision": PIN.get(), "pinned": True,
                "foundation_build": doc.get("foundation_build"), "generated_at": doc.get("built_at"), "current": not why,
                **({"why": why[0]} if why else {})}
    wanted, run = _read(home() / "wanted.json"), _read(home() / "refresh.json")
    if d is None:
        return {"state": "absent", "current": False,
                "why": "no corpus edition is served yet; " + _why_not(run, wanted)}
    out = {"state": "served", "edition": d.name, "revision": doc.get("revision"),
           "foundation_build": doc.get("foundation_build"), "generator": generator(doc), "generated_at": doc.get("built_at")}
    why = []
    if build_id and doc.get("foundation_build") != build_id:
        why.append(f"it was made on foundation build {doc.get('foundation_build')}, not the active {build_id}")
    if not wanted:
        why.append("what the current corpus calls for is not recorded")
    elif wanted.get("key") != d.name:
        why.append(f"the corpus, its tools or their settings changed (head {str(wanted.get('source_revision'))[:12]}); "
                   + _why_not(run, wanted))
    elif wanted.get("fetch"):
        why.append(wanted["fetch"])
    return {**out, "current": not why, **({"why": "; ".join(why)} if why else {})}


def status(build_id=None):
    """The stamp with coverage, stages and the last run, for lab_status."""
    d, doc = served()
    out = stamp(build_id)
    if doc:
        cov = doc.get("coverage") or {}
        out["coverage"] = {k: v for k, v in cov.items() if k != "not_compiled"}
        out["not_compiled"] = (cov.get("not_compiled") or [])[:20]
        out["indexes"] = {s: {"secs": r.get("secs"), "reused": r.get("reused"), **({"failed": str(r["failed"])[-300:]} if r.get("failed") else {})}
                          for s, r in (doc.get("stages") or {}).items()}       # an edition is made without a part that failed, and says so
    run = _read(home() / "refresh.json")
    if run:
        out["last_refresh"] = {k: run[k] for k in ("state", "stage", "started_at", "ended_at", "secs", "failed", "why",
                                                   "loogle") if run.get(k) is not None}
        if run.get("error"):
            out["last_refresh"]["error"] = run["error"][:600]
    return out
