"""Runs ONE file of a trial on the Bench in its own process: an alternative, the reference, or a check.  Not imported by
the Lab; started as `python3 -I -B trial_driver.py FILE` by `cascadelab trial run`, which writes the request on stdin.

The alternative receives exactly what the request passes: `initial` and `limits` once, through make(), then each
operation alone, through apply().  It never receives the reference, the workload file, the demand or the source
situation after loading, so a "hidden reread of the source" is impossible through the interface.  The process is not
otherwise confined (on the research server the job sandbox confines it to the workspace), but what it opens is observed.

Python alternative (file.py):  make(initial, limits) -> state;  apply(state, op) -> state;
                                observe(state, query) -> outcome  (see outcomes.py);  optional size(state) -> int
SQL alternative (file.sql.json, CASCADELAB-TRIAL-SQL-1):
  {"ddl": "CREATE TABLE ...", "load": {"sql": "INSERT INTO g VALUES (?, ?)"},  one execution per initial row
   "ops": {"delete": "DELETE FROM g WHERE x = ? AND y = ?"},      the op's arguments are bound in order
   "observe": {"counts": "SELECT x, COUNT(*) FROM g GROUP BY x ORDER BY x"},
   "outcome": "determination"}                                    rows become the value, as lists
  SQL runs under the Lab's SQLite authorizer (no ATTACH, PRAGMA or transaction control).

Request:  {"initial": ..., "limits": {...}, "ops": [[name, arg, ...], ...], "query": q}
           with "precondition": name    the reference also says which operation is the first unlawful one
           {"startup": true}    nothing is loaded: the digest of what this Python loads by itself
           {"check": function, "cases": [[input, value], ...]}     each case's answer from FILE's function
Reply:    {"checkpoints": [outcome after make, outcome after op 1, ...], "sizes": [...]?, "error": text?,
           "unlawful": index?, "answers": [...]?, "observed": what the file loaded and did (class Watch)}
"""
import hashlib
import importlib._bootstrap_external as _loader
import importlib.util
import json
import os
import sqlite3
import sys
import sysconfig
import threading
import traceback
from pathlib import Path

LAB = Path(__file__).resolve().parent.parent
PACKAGES = tuple(os.path.realpath(p) + os.sep for k, p in sysconfig.get_paths().items() if k in ("purelib", "platlib"))
STDLIB = tuple(os.path.realpath(p) + os.sep for k, p in sysconfig.get_paths().items() if k in ("stdlib", "platstdlib"))


def _standard(p):
    return p.startswith(STDLIB) and not any(x in p for x in (f"{os.sep}site-packages{os.sep}", f"{os.sep}dist-packages{os.sep}"))


def file_digest(p):
    """The SHA-256 of a file's bytes, or of a directory's names; None where there is neither."""
    try:
        if os.path.isdir(p):
            names = sorted(n for n in os.listdir(p) if n != "__pycache__")
            return hashlib.sha256("\n".join(names).encode("utf-8", "surrogateescape")).hexdigest()
        h = hashlib.sha256()
        with open(p, "rb") as f:
            while block := f.read(1 << 20):
                h.update(block)
        return h.hexdigest()
    except OSError:
        return None


class Watch:
    """What the file under trial opened, listed and started, from Python's audit events: `files` maps a path to its digest
    when it was first opened (a directory's is of its names, so a module that would shadow another shows; None: it was
    looked for and absent), and `unobserved` says what these events cannot follow.  An observation, not a confinement:
    whether a path exists, its size and its times can be asked without an event.  Left out: the standard library (named by the interpreter's
    version), the run's own scratch directory and what the driver itself loads."""
    STARTS = {"os.system", "os.exec", "os.posix_spawn", "os.spawn", "os.fork", "os.forkpty", "subprocess.Popen"}
    NETWORK = {"socket.connect", "socket.getaddrinfo", "socket.sendto", "socket.gethostbyname"}

    def __init__(self, guarded=False):
        self.guarded = guarded
        self.on, self.files, self.wrote, self.other = False, {}, set(), set()
        self.own = threading.local()
        self.scratch = os.path.realpath(os.getcwd()) + os.sep
        self.known = set()
        sys.addaudithook(self.hook)

    def start(self):
        self.known = set(sys.modules)
        self.on = True

    def path(self, p):
        if isinstance(p, bytes):
            p = os.fsdecode(p)
        if not isinstance(p, (str, os.PathLike)):
            return None                                       # an open descriptor: the opening was the event
        real = os.path.realpath(p)
        if (real + os.sep).startswith(self.scratch) or _standard(real + os.sep) or real == os.devnull:
            return None
        named = os.path.abspath(p)                            # as it was named, so a link pointed elsewhere shows
        return real if (named + os.sep).startswith(self.scratch) else named

    def read(self, p):
        if p := self.path(p):
            if p.startswith(("/dev/", "/proc/", "/sys/")):
                self.other.add(f"read {p}, which is not a file of fixed content")
            elif p not in self.files:
                self.files[p] = file_digest(p)
        return p

    def hook(self, event, args):
        if not self.on or getattr(self.own, "busy", False):
            return
        self.own.busy = True
        try:
            self.event(event, args)
        except Exception as e:                                # an observation that failed is a gap, never a silent one
            self.other.add(f"an event {event} could not be read ({type(e).__name__})")
        finally:
            self.own.busy = False

    def event(self, event, args):
        if event == "open":
            p, mode, flags = args
            if mode is None and isinstance(p, (str, bytes)) and not os.path.isabs(p) and not os.path.lexists(p):
                self.other.add("opened a file by a name relative to an open directory: which one is not observed")
                return
            writes = any(c in mode for c in "wax+") if isinstance(mode, str) else bool((flags or 0) & (os.O_WRONLY | os.O_RDWR))
            if not writes:
                self.read(p)
            elif p := self.path(p):
                self.wrote.add(p)
                self.other.add(f"wrote {p}, outside its scratch directory: state can outlive the run")
        elif event in ("os.listdir", "os.scandir"):
            self.read(args[0] if args[0] is not None else os.getcwd())
        elif event in self.STARTS:
            program = args[0] if args else None
            argv = args[1] if len(args) > 1 and isinstance(args[1], (list, tuple)) else []
            at = args[2] if event == "subprocess.Popen" and args[2] else os.getcwd()
            for a in (program, *argv):
                if isinstance(a, (str, bytes, os.PathLike)) and os.path.isfile(a := os.path.join(os.fsdecode(at), os.fsdecode(a))):
                    self.read(a)
            name = os.path.basename(os.fsdecode(program)) if isinstance(program, (str, bytes, os.PathLike)) else ""
            self.other.add(f"started another process ({event}{' ' + name if name else ''}): what it read is not observed")
        elif event in self.NETWORK:
            self.other.add(f"used the network ({event})")
        elif event in ("os.link", "os.symlink"):              # a second name for a file, which could then be opened as the run's own
            self.read(args[0])
        elif event == "sqlite3.connect":
            if not self.guarded:
                self.other.add("used SQLite, which can attach a file unseen")
            if args[0] not in (":memory:", "", b":memory:", b""):
                self.read(args[0])
                self.other.add(f"opened the database {os.fsdecode(args[0])}: state can outlive the run")
        elif event == "ctypes.dlopen" or event == "import" and args[1]:
            name = args[0] if event == "ctypes.dlopen" else args[1]
            if name and (event == "ctypes.dlopen" or self.path(name)):
                self.read(name) if os.path.exists(name) else None
                self.other.add(f"loaded native code ({os.path.basename(os.fsdecode(name))}): what it reads is not observed")

    def report(self):
        self.on = False
        for n, m in list(sys.modules.items()):
            f = getattr(m, "__file__", None)
            if isinstance(f, str) and n not in self.known:
                self.read(f)
        moved = sorted(p for p, d in self.files.items() if p not in self.wrote and file_digest(p) != d)
        return {"files": self.files, "unobserved": sorted(self.other), "changed_during_run": moved}


def startup():
    """The digest of what the installation loads into every Python process before any file is asked for (.pth files)."""
    files = {f for m in list(sys.modules.values()) if isinstance(f := getattr(m, "__file__", None), str)
             and not _standard(os.path.realpath(f)) and not Path(f).resolve().is_relative_to(LAB)}
    return hashlib.sha256("\n".join(sorted(str(file_digest(f)) for f in files)).encode()).hexdigest()


def fresh_sources():
    """Compile what stands outside the standard library and the installed packages from its source: a cached .pyc with
    the source's size and time would run in place of the text that is digested."""
    cached = _loader.cache_from_source

    def cache_from_source(path, *a, **k):
        p = os.path.realpath(path)
        if not _standard(p) and not p.startswith(PACKAGES):
            raise NotImplementedError
        return cached(path, *a, **k)
    _loader.cache_from_source = cache_from_source


def python_alt(path):
    spec = importlib.util.spec_from_file_location("trial_alternative", path)
    mod = sys.modules[spec.name] = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class SqlAlt:
    def __init__(self, path, guard):
        self.spec = json.loads(Path(path).read_text())
        self.guard = guard

    def make(self, initial, limits):
        db = sqlite3.connect(":memory:", isolation_level=None)
        db.set_authorizer(self.guard)
        db.executescript(self.spec["ddl"])
        ld = self.spec.get("load") or {}
        if ld:
            db.executemany(ld["sql"], [tuple(r) for r in initial])
        return db

    def apply(self, db, op):
        sql = (self.spec.get("ops") or {}).get(op[0])
        if sql is None:
            raise ValueError(f"no SQL for operation {op[0]!r}")
        db.execute(sql, tuple(op[1:]))
        return db

    def observe(self, db, query):
        sql = (self.spec.get("observe") or {}).get(query)
        if sql is None:
            return {"kind": "error", "why": f"no SQL for query {query!r}"}
        rows = [list(r) for r in db.execute(sql).fetchall()]
        return {"kind": self.spec.get("outcome", "determination"), "value": rows}

    def size(self, db):
        return sum(db.execute(f"SELECT COUNT(*) FROM {t}").fetchone()[0]
                   for (t,) in db.execute("SELECT name FROM sqlite_master WHERE type='table'").fetchall())


def said(outcome):
    """An outcome as it is at this moment: what the alternative does to its objects later changes nothing."""
    text = json.dumps(outcome, ensure_ascii=False)
    text.encode()
    return json.loads(text)


def play(alt, req, out):
    out.update(checkpoints=[], sizes=[])
    size, pre = getattr(alt, "size", None), req.get("precondition")
    st = alt.make(req["initial"], req.get("limits") or {})
    out["checkpoints"].append(said(alt.observe(st, req["query"])))
    if size:
        out["sizes"].append(size(st))
    for i, op in enumerate(req.get("ops") or []):
        if pre and "unlawful" not in out and not alt.lawful(pre, st, list(op)):
            out["unlawful"] = i
        st = alt.apply(st, list(op))
        out["checkpoints"].append(said(alt.observe(st, req["query"])))
        if size:
            out["sizes"].append(size(st))


def ask(fn, cases):
    out = []
    for given, value in cases:
        try:
            r = fn(given, value)
            out.append({"answer": {k: r.get(k) for k in ("ok", "why")} if isinstance(r, dict) else bool(r)})
        except Exception as e:
            out.append({"raised": [type(e).__name__, str(e)]})
    return out


def main():
    path = sys.argv[1]
    req = json.loads(sys.stdin.read())
    reply = os.fdopen(os.dup(1), "w")                         # what the file prints is no part of the reply
    os.dup2(2, 1)
    if "startup" in req:
        json.dump({"startup": startup()}, reply)
        reply.flush()
        return
    guard = None
    if path.endswith(".sql.json"):
        sys.path.insert(0, str(LAB))
        from cascadelab.sql.core import Guard
        guard = Guard()
        sys.path.pop(0)
    fresh_sources()
    out, watch = {}, Watch(guard is not None)
    watch.start()
    try:
        alt = SqlAlt(path, guard) if guard else python_alt(path)
        if "check" in req:
            out["answers"] = ask(getattr(alt, req["check"]), req["cases"])
        else:
            play(alt, req, out)
    except Exception as e:                      # the alternative's own failure is data, not a runner failure
        plain = lambda t: t.encode("utf-8", "backslashreplace").decode()  # noqa: E731
        out["error"] = plain(f"{type(e).__name__}: {e}")
        out["traceback"] = plain(traceback.format_exc()[-2000:])
    out["observed"] = watch.report()
    if not out.get("sizes"):
        out.pop("sizes", None)
    json.dump(out, reply)
    reply.flush()


if __name__ == "__main__":
    main()
