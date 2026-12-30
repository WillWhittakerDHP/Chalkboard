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
from functools import lru_cache
from pathlib import Path

from . import core as C

SCHEMA = "CASCADE-CORPUS-EDITION-1"
PIN: contextvars.ContextVar = contextvars.ContextVar("cascade_corpus_pin", default=None)     # trials.py: a commit, per call
SNAP: contextvars.ContextVar = contextvars.ContextVar("cascade_corpus_snapshot", default=None)  # bind(): one call's edition


def home() -> Path:
    return Path(os.environ.get("CASCADE_CORPUS_DIR") or (C.ROOT / "shared/corpus"))


def _read(path):
    """Read a small routing record anew. Same-length writes may share a clock tick."""
    try:
        return json.loads(path.read_bytes())
    except (OSError, ValueError):
        return None


def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True).encode()).hexdigest()


def mark(path):
    try:
        st = path.stat()
        return st.st_dev, st.st_ino, st.st_mtime_ns, st.st_ctime_ns, st.st_size
    except OSError:
        return None


def built_revision(doc):
    return (doc or {}).get("built_revision") or (doc or {}).get("revision")


def output(doc, stage):
    return (((doc or {}).get("stages") or {}).get(stage) or {}).get("output")


def _record(d):
    doc = _read(d / "EDITION.json")
    if not isinstance(doc, dict) or doc.get("schema") != SCHEMA:
        return None, None
    # The refresh writes its independent aggregate last. Never join a stage to
    # another edition, even if the replacement files and their own metadata agree.
    stages = doc.get("stages", {})
    if not isinstance(stages, dict) or any(not isinstance(r, dict) or not isinstance(r.get("inputs", {}), dict)
                                           for r in stages.values()):
        raise C.GatewayError("the edition has malformed stage records")
    if "outputs" in doc:
        outputs = {s: r["output"] for s, r in stages.items() if "output" in r}
        if doc["outputs"] != digest(outputs) or any(
                outputs.get(k) != v for r in stages.values() for k, v in r.get("inputs", {}).items()):
            raise C.GatewayError("the edition has inconsistent stage records")
    return d, doc


# refresh.output_digest uses this order for stages publishing individual files.
# A directory stage instead commits to every relative path in sorted Path order.
_FILES = {"facts": ("facts.jsonl", "wanted.json", "headers.json", "FACTS.json"),
          "population": ("structure.jsonl", "POPULATION.json"), "leads": ("leads.json",),
          "reasoning": ("leads.json", "more.json", "uses.json"), "resolver": ("resolver.json",)}


def _sha(raw):
    return hashlib.sha256(raw).hexdigest()


@lru_cache(maxsize=32)
def _members(directory, expected, foundation, build):
    """Open an immutable edition once per output. Keep digests, never a file or a reader's words."""
    stage = directory.name
    names = _FILES.get(stage)
    paths = ([directory / n for n in names] if names else
             [p for p in sorted(directory.rglob("*")) if p.is_file() and "__pycache__" not in p.parts])
    reads, contents = [], {}
    for path in paths:
        raw = path.read_bytes()
        contents[path] = h = _sha(raw)
        if path.name in ("META.json", "POPULATION.json"):
            # refresh.build stamps the two copied records after hashing the
            # original stage. Restore just those fields when checking its digest.
            meta = json.loads(raw)
            meta.pop("generated_at", None)
            if path.name == "POPULATION.json":
                if build and meta.get("foundation") != build:
                    raise C.GatewayError("population and edition use different foundation builds")
                meta.update(revision=meta["build"]["checkout"], foundation=foundation)
            elif "foundation_build" in meta["source"]:
                if meta["source"].pop("foundation_build") != build:
                    raise C.GatewayError("index and edition use different foundation builds")
            h = digest(meta)
        reads.append([path.relative_to(directory).as_posix(), h])
    if digest(reads if names else [[stage, digest(reads)]]) != expected:
        raise C.GatewayError(f"the {stage} files do not match the edition's output")
    return contents


def verify(directory, raw, record):
    """Compare the bytes being parsed, not another opening of their paths, with the bound refresh output."""
    expected = output(record, directory.name)
    if not expected:
        if (record or {}).get("outputs"):
            raise C.GatewayError(f"this edition has no verified {directory.name} output")
        return
    try:
        members = _members(directory, expected, record.get("foundation"), record.get("foundation_build"))
        if any(_sha(b) != members.get(directory / n) for n, b in raw.items()):
            raise C.GatewayError(f"the {directory.name} files changed under their edition label")
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise C.GatewayError(f"the edition's {directory.name} could not be verified") from e


def artifact(directory, name):
    """A file of this call's edition. Reject a path referring to a different release of it."""
    home, doc = served()
    if directory.parent != home:
        raise C.GatewayError("the corpus edition changed during this read")
    raw = (directory / name).read_bytes()
    verify(directory, {name: raw}, doc)
    return raw


def read_json(directory, name):
    try:
        return json.loads(artifact(directory, name))
    except (OSError, ValueError):
        return None


def record(directory):
    """Use the bound record even when its directory name has been reused."""
    bound = SNAP.get()
    if bound and bound[0][0] == directory:
        return bound[0][1]
    return _record(directory)[1]


def bind():
    """Resolve the served edition for the call that begins (trials.gate, before every tool). Everything the call reads,
    and what signs its answer, is then of that one edition as it was named then, whatever is published, renamed or
    removed while the call runs: the next call sees the next one. Outside a call nothing is bound, and each look reads."""
    try:
        snapshot = _resolve()
    except C.GatewayError as exc:
        # This runs before Ops as well as research calls. Preserve the diagnostic and
        # bind absence for the whole call, even if current changes before the next read.
        SNAP.set(((None, None), str(exc)))
    else:
        SNAP.set((snapshot,))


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
        return _record(d) if row.get("state") == "ok" else (None, None)
    try:
        d = (home() / "current").resolve(strict=True)
    except (OSError, RuntimeError):
        return None, None
    return _record(d)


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
    snapshot = SNAP.get()
    if d is None and snapshot and len(snapshot) > 1:
        return {"state": "absent", "current": False, "why": snapshot[1],
                **({"revision": PIN.get(), "pinned": True} if PIN.get() else {})}
    provenance = {"outputs": doc.get("outputs"), "sources": doc.get("sources")} if doc else {}
    if doc and doc.get("built_revision"):
        provenance["built_revision"] = built_revision(doc)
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
        return {**provenance, "state": "served", "edition": d.name, "revision": PIN.get(), "pinned": True,
                "built_revision": built_revision(doc), "retained": True, "generator": generator(doc),
                "foundation_build": doc.get("foundation_build"), "generated_at": doc.get("built_at"), "current": not why,
                **({"why": why[0]} if why else {})}
    wanted, run = _read(home() / "wanted.json"), _read(home() / "refresh.json")
    if d is None:
        return {"state": "absent", "current": False,
                "why": "no corpus edition is served yet; " + _why_not(run, wanted)}
    out = {**provenance, "state": "served", "edition": d.name, "revision": doc.get("revision"),
           "foundation_build": doc.get("foundation_build"), "generator": generator(doc), "generated_at": doc.get("built_at")}
    why = []
    if build_id and doc.get("foundation_build") != build_id:
        why.append(f"it was made on foundation build {doc.get('foundation_build')}, not the active {build_id}")
    if (home() / "current").resolve() != d:
        out["retained"] = True
        why.append("the request retained its starting edition through publication")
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
