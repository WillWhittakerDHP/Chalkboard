"""The corpus facts of the served edition (CASCADE-FACTS-1; CascadeMemory/consolidation/facts.py makes them).

One row per declaration somebody wrote, in the adopted foundation, the research corpus and the maintained files: where
it is, its digests, what it names, what it is established by, its roles, and the open statements (`Cascade.Wanted`)
it assumes or rests on.  This module reads them and nothing else: a view, a review or the sweep that needs a fact asks
here, so there is one extraction and one answer.  None is served until a corpus edition is.

Who refers to whom is read from the graph the same edition publishes (`graph/`, CascadeMemory/consolidation/graph.py):
every compiled reference of the dump, by layer, with those made only inside the parts Lean generated for a declaration.
A row's own `refs` are a summary of that (what its meaning names, and what else its proof does) and leave some out;
they answer only for an edition that publishes no graph, and the answer then says that it is not complete.
"""
from __future__ import annotations

import hashlib
import json
import threading
from collections import Counter
from functools import cached_property
from pathlib import Path

from . import core as C, edition as ED

SCHEMA = "CASCADE-FACTS-1"
LAYERS = {"statement": 1, "definition": 2, "proof": 4}      # graph.py's bits; each shifted by GENERATED: only in generated parts
GENERATED = 3
BITS = {**LAYERS, **{f"generated_{k}": b << GENERATED for k, b in LAYERS.items()}}
SUMMARY = ("it is read from each declaration's written references, which leave out a use made only inside the parts Lean "
           "generated for a declaration and a proof's use of what the statement also names, and which give a definition's "
           "body as `statement`")
_CACHE: dict = {}
_READING = threading.Lock()                  # one reader of an edition not read yet; the others wait for what it reads


class Facts:
    def __init__(self, path: Path, meta: dict, rows: dict, wanted: dict, headers: dict | None = None, references=None, ambiguous=()):
        self.path, self.meta, self.rows, self.wanted = path, meta, rows, wanted
        self.ambiguous = frozenset(ambiguous)
        self.headers = headers or {}                # file -> its opening comment; none in an edition made before them
        self.references = references if isinstance(references, dict) else None       # the edition's graph, or why it has none
        self.no_references = references if isinstance(references, str) else "this edition publishes no graph of references"

    def get(self, name):
        if name in self.ambiguous:
            raise C.GatewayError("ambiguous declaration in the served corpus: " + name)
        return self.rows.get(name)

    @cached_property
    def _users(self):
        """What each name is referred to by: [{user's index: bits}] by index for a graph, else {name: {user: bits}}."""
        g = self.references
        if g:
            into = [{} for _ in g["names"]]
            for i, es in enumerate(g["uses"]):
                for j, b in es.items():
                    into[j][i] = b
            return into
        out: dict = {}
        for n in self.rows:
            for x, bits in self._written(n).items():
                out.setdefault(x, {})[n] = bits
        return out

    def _written(self, name):
        """{name: bits} from a row's own references: its meaning as `statement`, what else its proof names as `proof`."""
        refs, out = (self.rows.get(name) or {}).get("refs") or {}, {}
        for side in ("statement", "proof"):
            for x in refs.get(side, ()):
                out[x] = out.get(x, 0) | LAYERS[side]
        return out

    def near(self, name, direction):
        """{name: bits} one reference away: what `name` refers to ("uses") or what refers to it ("used_by")."""
        self.get(name)
        g = self.references
        if g:
            i = g["at"].get(name)
            es = {} if i is None else (self._users if direction == "used_by" else g["uses"])[i]
            out = {g["names"][j]: b for j, b in es.items()}
        else:
            out = (self._users.get(name) or {}) if direction == "used_by" else self._written(name)
        if not self.ambiguous.isdisjoint(out):
            raise C.GatewayError("a reference has more than one declaration of that name")
        return out

    def users(self, name):
        """{"statement", "proof", "generated"}: the written declarations whose meaning (statement, definition) names it,
        those whose proof alone does, and those where only a part Lean generated for them does."""
        out = {"statement": [], "proof": [], "generated": []}
        for n, b in sorted(self.near(name, "used_by").items()):
            out["statement" if b & 3 else "proof" if b & 4 else "generated"].append(n)
        return out

    @property
    def complete(self):
        """(whether an answer about who refers to whom misses nothing in this edition, why not)."""
        g = self.references
        return (g["complete"], g["why"]) if g else (False, [f"{self.no_references}: {SUMMARY}"])

    @cached_property
    def closures(self):
        """closure digest -> the names of the statements that have it."""
        out: dict = {}
        for n, r in self.rows.items():
            out.setdefault(r["digests"]["closure"], []).append(n)
        return out

    def trace(self, name, direction, transitive=False):
        """What a written declaration refers to, or what refers to it, in the foundation and the corpus together, nearest
        first.  `in`: the layers of the reference; `through_generated_parts`: those of them made only inside parts Lean
        generated for the declaration that refers."""
        seen, level, far = {name}, [name], 0
        out = []
        while level and (transitive or not far):
            far, after = far + 1, []
            for n in level:
                for x, b in sorted(self.near(n, direction).items()):
                    if x in seen:
                        continue
                    seen.add(x)
                    after.append(x)
                    r = self.rows.get(x) or {}
                    only = [k for k, v in LAYERS.items() if b & v << GENERATED]
                    out.append({"name": x, "in": [k for k, v in LAYERS.items() if b & (v | v << GENERATED)],
                                **({"through_generated_parts": only} if only else {}),
                                **{k: r[k] for k in ("kind", "module", "tier") if r.get(k)},
                                **({"distance": far, "through": n} if transitive else {})})
            level = after
        return out

    def like(self, name, limit=5):
        """Declarations a wrongly written full name may have meant: the same components with the root added or
        dropped, else the longest matching ending."""
        parts = [p for p in name.split(".") if p]
        parts = parts[1:] if parts[:1] == ["Cascade"] else parts
        for k in range(len(parts)):
            end = ".".join(parts[k:])
            hit = sorted(n for n in self.rows if n == end or n.endswith("." + end))
            if hit:
                return hit[:limit]
        return []

    def stated_with(self, name):
        """Every written construction a statement unfolds through, nearest first."""
        seen, queue, out = {name}, list((self.rows.get(name) or {}).get("refs", {}).get("statement", ())), []
        while queue:
            n = queue.pop(0)
            if n in seen or n not in self.rows:
                continue
            seen.add(n)
            if self.rows[n]["kind"] != "theorem":
                out.append(n)
                queue += self.rows[n]["refs"]["statement"]
        return out


def load(directory=None):
    """(Facts | None, why). The served edition's, or those in `directory` (tests, a Phase C edition)."""
    d = Path(directory) if directory else None
    if d is None:
        home, _ = ED.served()
        if home is None:
            return None, ED.stamp().get("why") or "no corpus edition is served yet"
        d = home / "facts"
    doc = ED.record(d.parent)
    identity = (str(d), ED.output(doc, "facts"), ED.output(doc, "graph"),
                *(ED.mark(d / n) for n in ("FACTS.json", "facts.jsonl", "wanted.json", "headers.json")),
                *(ED.mark(d.parent / "graph" / n) for n in ("files.json", "manifest.json", "names.json", "uses.json")))
    hit = _CACHE.get(identity)
    if hit:
        return hit, None
    with _READING:
        hit = _CACHE.get(identity)
        if hit:
            return hit, None
        f, why = _read(d)
        if f:
            while len(_CACHE) > 1:
                _CACHE.pop(next(iter(_CACHE)))
            _CACHE[identity] = f
        return f, why


def _read(d):
    try:
        doc = ED.record(d.parent)
        manifest = (d / "FACTS.json").read_bytes()
        meta = json.loads(manifest)
        if meta.get("schema") != SCHEMA:
            return None, f"the facts at {d} have schema {meta.get('schema')!r}, not {SCHEMA}"
        raw = {n: (d / n).read_bytes() for n in ("facts.jsonl", "wanted.json", "headers.json")
               if n != "headers.json" or n in meta["files"]}
        ED.verify(d, {**raw, "FACTS.json": manifest}, doc)
        bad = [n for n, b in raw.items() if hashlib.sha256(b).hexdigest() != meta["files"].get(n)]
        if bad:
            return None, f"{bad[0]} is not the file FACTS.json describes"
        strings: dict = {}                      # names repeat in every reference list: keep one copy of each
        keep = lambda pairs: {k: [strings.setdefault(x, x) if isinstance(x, str) else x for x in v]
                              if isinstance(v, list) else v for k, v in pairs}
        rows: dict = {}
        ambiguous = set()
        for line in raw.pop("facts.jsonl").splitlines():
            r = json.loads(line, object_pairs_hook=keep)
            if r["name"] in rows:
                ambiguous.add(r["name"])
            rows[r["name"]] = r
        wanted, headers = json.loads(raw["wanted.json"]), json.loads(raw.get("headers.json", "{}"))
    except (OSError, ValueError, KeyError) as e:
        return None, f"the edition's facts cannot be read: {e}"
    graph = _references(d.parent, strings, meta["files"].get("facts.jsonl"))
    if isinstance(graph, dict):
        ambiguous.update(graph["ambiguous"])
    for name in ambiguous:
        rows.pop(name, None)
    f = Facts(d, meta, rows, wanted, headers, graph, ambiguous)
    return f, None


def _references(home, strings, facts=None):
    """The graph of references the edition at `home` publishes: the graph its record says it wrote, each file the one
    listed, written beside the facts read here (`facts`, their digest); or why there is none."""
    there = home / "graph"
    doc = ED.record(home)
    said = ED.output(doc, "graph")
    try:
        listed = json.loads((there / "files.json").read_bytes())["files"]
    except (OSError, ValueError, KeyError):
        why = (((doc or {}).get("stages") or {}).get("graph") or {}).get("failed")
        return "this edition publishes no graph of references" + (f" (making it failed: {str(why)[-200:]})" if why else "")
    try:
        raw = {n: (there / n).read_bytes() for n in ("manifest.json", "names.json", "uses.json")}
        bad = [n for n, b in raw.items() if hashlib.sha256(b).hexdigest() != (listed.get(n) or [0, None])[1]]
        if bad:
            return f"graph/{bad[0]} is not the file this edition wrote"
        try:
            ED.verify(there, raw, doc)
        except C.GatewayError:
            return "this edition's graph of references is not the graph its record says it wrote"
        man, named, used = (json.loads(raw[n]) for n in ("manifest.json", "names.json", "uses.json"))
        if not man["view"] == named["view"] == used["view"] or man["bits"] != BITS or len(named["names"]) != len(used["uses"]):
            return "this edition's graph of references is not one graph in the layers read here"
        if (man.get("inputs") or {}).get("facts.jsonl") != facts:      # which tier and module a name has would be other facts'
            return "this edition's graph of references was not written beside the facts it serves"
        names = [strings.setdefault(n, n) for n in named["names"]]
        ambiguous = [n for n, k in Counter(names).items() if k > 1]
        uses = []
        for es in used["uses"]:
            j, row = 0, {}
            for step, b in zip(es[::2], es[1::2]):
                j += step
                row[j] = b
            uses.append(row)
        if any(j >= len(names) for row in uses for j in row):
            return "this edition's graph of references names a declaration it does not list"
    except (OSError, ValueError, KeyError, TypeError) as e:
        return f"this edition's graph of references cannot be read ({e})"
    whole = bool(man.get("complete")) and bool((man.get("layers") or {}).get("exact"))
    why = list(man.get("why_incomplete") or ()) or ([] if whole else ["the edition's graph does not say that it is complete and exact"])
    if said is None:
        whole, why = False, why + ["the edition's record does not name the graph it wrote, so that this graph is this edition's was not checked"]
    return {"names": names, "ambiguous": ambiguous, "at": {n: i for i, n in enumerate(names)}, "uses": uses, "complete": whole, "why": why,
            "view": man["view"], "outside": named.get("outside")}


def served():
    """The served edition's facts, or a refusal: without them nothing can be read or judged against the mathematics."""
    f, why = load()
    if f is None:
        raise C.GatewayError(f"the corpus facts are not served, so nothing can be read or judged against them: {why}")
    return f
