#!/usr/bin/env python3
"""The whole dependency graph of a population: complete answers a page at a time, routes, returns, cuts and controls.

    dependencies.py [--from WHERE] coverage                          what the graph holds, what it leaves out and what it is of
    dependencies.py [--from WHERE] uses NAME | used-by NAME [--transitive] [--in PREFIX …] [--offset N] [--limit N]
    dependencies.py [--from WHERE] export --out FILE                 every edge, one JSON line each
    dependencies.py [--from WHERE] path A B [--all-in PREFIX …]      one shortest route, and how many there are
    dependencies.py [--from WHERE] cut A B [--keep PREFIX …]         a smallest set of declarations every route passes
    dependencies.py [--from WHERE] joint A B [C …]                   what rests on all of them at once, and whether one declaration stands for that
    dependencies.py [--from WHERE] gates NAME [--of USER] [--min N] [--max N]   which users reach NAME only through another of its users,
                                                                     and how many each such gate carries; with --of, what every route of one user passes
    dependencies.py [--from WHERE] corner A B C [--check D] [--clamp]   the fourth corner B + C - A on what each rests on: whether it is
                                                                     a set at all, whether anything could rest on exactly it, what
                                                                     does, and what is nearest
    dependencies.py [--from WHERE] exchange A B [--vacant]           every C that the difference between A and B applies to, with the
                                                                     D at its fourth corner, or the places where there is none
    dependencies.py [--from WHERE] counts NAME [--with OTHER] [--inclusive] [--first LAYERS] [--min N]
                                                                     how many routes lead to each thing it rests on, exactly,
                                                                     with their sums; two declarations coordinate by coordinate;
                                                                     --first keeps the routes whose first step is in those layers
    dependencies.py [--from WHERE] respond (--ban NAME … | --bans FILE | --draw N --seed S) [--in PREFIX …] [--class-of NAME]
                                                                     which declarations each ban bars, the classes that answer alike,
                                                                     and which single bans would split one class.  A ban is a name,
                                                                     {"any": […]}, {"all": […]} or {"to": NAME, "routes": K, "first": LAYERS}
    dependencies.py [--from WHERE] score [NAME] [--in PREFIX …] [--against FILE]
                                                                     each declaration a prime, and what it rests on as the exact
                                                                     number of routes to each: the score is their sum, computed
                                                                     twice; with NAME that declaration's row; with --against a
                                                                     whole list an earlier `score --out` wrote, exactly what changed
    dependencies.py [--from WHERE] every single-use | alike | together [--at-least N] | address [--depth N]   [--in PREFIX …]
                                                                     one family of observations over every declaration, or every
                                                                     pair, of the population: all of them, counted, with what was
                                                                     left out and why.  --out FILE writes them and gives their digest
    dependencies.py [--from WHERE] word --labels FILE A B A …        is this sequence of labels realized, and how
    dependencies.py [--from WHERE] returns --labels FILE [--label L …]     first and repeated returns to a label
    dependencies.py [--from WHERE] controls --labels FILE (--word "A B A" | --return L) [--shuffle module|level|declaration]
                                                                     the same question with the labels dealt again

Common options: --layers statement,body,proof   --direct-only (leave out what only a generated part refers to)
                --out FILE (the whole answer, never a page)
                --reverse (follow users instead of what is used), for path, cut, word, returns and controls; the others refuse it

WHERE is `dump` (this checkout's own `finder.py dump`: every constant, exact), `edition` (what the server serves: the graph it
publishes, which is its dump's, checked as it is read), or a directory holding either.  Default: the dump when it is there and whole,
else the edition; the answer always says which.  An edition that publishes no graph is refused: nothing is rebuilt from its other files.

An edge A -> B says that A refers to B, in one or more layers:

    statement   in what A says: a theorem's or definition's type, a type's constructors and fields
    body        in a definition's value
    proof       in a theorem's proof
    `via`       only inside parts Lean generated for A (`A._proof_1`, `A.match_1`); these are A's own uses all the same,
                in whichever module Lean realized the part (`A.eq_1` stands in the module that first unfolds A)

Constants outside the population (Mathlib, Lean) are not nodes: they are counted, and not followed.

Labels are yours, any classification at all: {"label": ["Module.Prefix", "Name.Space", "A.declaration"], …}.  They may
overlap, nest and leave declarations out.  A selector matches a declaration or module of that name and everything below
it.  Nothing here supplies a classification.

`word` keeps four questions apart, from the strongest to the weakest:

    contiguous  one route whose successive declarations bear the letters, one each
    stuttering  one route that may stay in a letter for several declarations and passes through no other declaration
    gapped      one route that meets the letters in order, with anything between
    projected   between each two successive letters there is some edge.  The edges need not join up: this is what a
                diagram of the labels shows, and it can hold where no route exists

A return to a label leaves it and comes back along one route; a first return meets the label only at its two ends.
In a graph without cycles every route is finite, so `most` is a true maximum and not a search limit.

Every answer has `complete`, with the reasons when it is not.  `nothing` tells an answer that is empty because there is
nothing from one that is empty because something was not read."""
import argparse
import collections
import hashlib
import json
import pathlib
import random
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

SCHEMA = "CASCADE-DEPENDENCIES-1"
EDITION = pathlib.Path("/lab/corpus/current")
LAYERS = ("statement", "body", "proof")
BIT = {"statement": 1, "body": 2, "proof": 4}
VIA = 8                 # shifted copies of the three bits: the layer is reached only through generated parts
GRAPH_BITS = {"statement": 1, "definition": 2, "proof": 4, "generated_statement": 8, "generated_definition": 16, "generated_proof": 32}   # graph.py's names for them
READERS = ("dependencies.py", "incidence.py", "families.py", "finder.py", "tree.py", "Dump.lean")          # what decides what a dump's graph is


class Refused(SystemExit):
    pass


# -- reading a population

class Graph:
    """Nodes are the declarations somebody wrote.  `out[i]` is {j: bits}: the low three bits are layers in which i
    itself refers to j, the next three layers in which only generated parts of i do."""

    def __init__(self, names, rows, out, about):
        self.names, self.rows, self.out, self.about = names, rows, out, about
        self.at = {n: i for i, n in enumerate(names)}
        self.into = [{} for _ in names]
        for i, es in enumerate(out):
            for j, b in es.items():
                self.into[j][i] = b

    def view(self, layers=LAYERS, direct_only=False, reverse=False, keep=None):
        """Adjacency (sorted lists) under a choice of layers and direction; `keep(i)` leaves nodes out."""
        mask = sum(BIT[x] for x in layers)
        if not direct_only:
            mask |= mask * VIA
        side = self.into if reverse else self.out
        ok = [True] * len(self.names) if keep is None else [bool(keep(i)) for i in range(len(self.names))]
        return [sorted(j for j, b in es.items() if b & mask and ok[j]) if ok[i] else [] for i, es in enumerate(side)]

    def find(self, name):
        if name in self.at:
            return self.at[name]
        tail = [n for n in self.names if n.endswith("." + name)]
        if len(tail) == 1:
            return self.at[tail[0]]
        owner = next((n for n in prefixes(name) if n in self.at), None)
        why = (f"{len(tail)} declarations end in it: {', '.join(sorted(tail)[:8])}" if tail else
               f"it may be generated for {owner}, which answers for its parts" if owner else
               "the population does not hold it; that says nothing about whether it exists elsewhere")
        raise Refused(json.dumps({"schema": SCHEMA, "name": name, "found": False, "why": why}, ensure_ascii=False))

    def layers_of(self, bits):
        own = [x for x in LAYERS if bits & BIT[x]]
        via = [x for x in LAYERS if bits & BIT[x] * VIA]
        return {"layers": [x for x in LAYERS if x in own or x in via], **({"via": via} if via else {})}

    def said(self, i):
        r = self.rows[i]
        return {"name": self.names[i], "kind": r["kind"], "module": r["module"], "tier": r["tier"]}


def prefixes(name):
    parts = name.split(".")
    return (".".join(parts[:k]) for k in range(len(parts) - 1, 0, -1))


def from_dump(dump):
    """The graph of a dump, kept beside it under the digests of what it was read from and by."""
    dump = pathlib.Path(dump)
    units = tree.read_json(dump / "INDEX.json")["units"]
    key = tree.digest_obj([tree.file_sha(dump / "INDEX.json"), *(tree.file_sha(HERE / n) for n in READERS),
                           [tree.file_sha(dump / u["dump"]) for _, u in sorted(units.items()) if u.get("dump")]])
    kept = dump.parent / "dependencies.json"
    old = tree.read_json(kept)
    if old.get("key") == key:
        return Graph(old["names"], old["rows"], [{int(j): b for j, b in es.items()} for es in old["out"]], old["about"])
    g = read_dump(dump)
    try:
        tree.write_json(kept, {"key": key, "names": g.names, "rows": g.rows, "out": g.out, "about": g.about})
    except OSError:
        pass                                    # a read-only place: read again next time
    return g


def read_dump(dump):
    """The graph of a dump: its incidence (incidence.py: every compiled constant with what it names, by role) projected
    onto the declarations somebody wrote, and what families.py knows of each of those.  The projection is incidence.py's
    and is made nowhere else: a generated part's references are its owner's, in whichever unit Lean realized the part."""
    import families
    import incidence
    dump = pathlib.Path(dump)
    inc = incidence.Incidence(of=incidence.records(dump, dump.parent / "incidence" / "kept"))       # where the refresh keeps it: only new units are read
    tops, out, outside, unowned = incidence.project(inc)
    an = families.Analysis(dump)
    pop = an.pop
    row = {(d["unit"], d["name"]): d for d in pop.decls}
    names, rows = [], []
    for k, i in enumerate(tops):
        unit = inc.unit[i]                       # both number the units the dump read in the order of their names
        d = row[unit, inc.name[i]]
        names.append(inc.name[i])
        rows.append({"kind": d["kind"], "module": d.get("module"), "file": pop.file[unit], "tier": pop.tier[unit],
                     "digest": an.B.dig[d["i"]], "private": bool(d.get("private")),
                     "size": [d["type"].get("n", 0), (d.get("value") or {}).get("n", 0)],
                     "line": (d.get("range") or [None])[0], "end": (d.get("range") or [None, None])[1], "outside": outside[k]})
    units = pop.index["units"]
    left = {u: r["state"] for u, r in units.items() if r["state"] != "ok"}
    about = {"from": "dump", "layers": "exact", "foundation": pop.index.get("foundation"),
             "sources": (pop.index.get("build") or {}).get("sources"), "checkout": (pop.index.get("build") or {}).get("checkout"),
             "made_by": pop.index.get("tool"), "units": len(units), "units_left_out": left,
             "generated_parts_without_an_owner": unowned}
    return Graph(names, rows, out, about)


def from_edition(home):
    """The graph an edition publishes (`graph/`, graph.py): the dump's own edges, read back and checked against what the
    edition says it wrote.  Nothing is reconstructed: an edition that publishes none is refused, and says why."""
    home = pathlib.Path(home).resolve()         # one edition, though the name it was asked by is given to another meanwhile
    doc = tree.read_json(home / "EDITION.json")
    there = home / "graph"

    def held(path):                             # read once: what is checked is what is parsed
        try:
            return path.read_bytes()
        except OSError:
            return None
    sha = lambda b: hashlib.sha256(b).hexdigest()
    raw = {n: held(there / n) for n in ("files.json", "manifest.json", "names.json", "uses.json")}
    try:
        listed = (json.loads(raw["files.json"]) if raw["files.json"] else {}).get("files") or {}
    except ValueError:
        listed = {}
    if not listed:
        why = ((doc.get("stages") or {}).get("graph") or {}).get("failed")
        raise Refused(f"{home} publishes no graph of references" + (f" (making it failed: {why[-300:]})" if why else "") +
                      ": what its declarations use is not known from it.  A dump answers (`tree.py build`, `finder.py dump`, `--from dump`)")
    for n in ("manifest.json", "names.json", "uses.json"):
        if n not in listed or raw[n] is None or sha(raw[n]) != listed[n][1]:
            raise Refused(f"{there / n} is not the file the edition wrote")
    man, named, used = (json.loads(raw[n]) for n in ("manifest.json", "names.json", "uses.json"))
    if not man["view"] == named["view"] == used["view"] or man["bits"] != GRAPH_BITS:
        raise Refused(f"{there} is not one graph in the layers read here")
    gaps = []                                   # what makes an answer from here less than whole, beside units and layers
    wrote = ((doc.get("stages") or {}).get("graph") or {}).get("output")
    if wrote is None:
        gaps.append("the edition's record does not name the graph it wrote: that this graph is this edition's was not checked")
    else:                                       # refresh.output_digest of the directory, over the bytes held here
        files = sorted(q for q in there.rglob("*") if q.is_file() and "__pycache__" not in q.parts)
        here = tree.digest_obj([[there.name, tree.digest_obj([[q.relative_to(there).as_posix(), sha(raw[q.name]) if q.parent == there and raw.get(q.name)
                                                               is not None else tree.file_sha(q)] for q in files])]])
        if here != wrote:
            raise Refused(f"{there} is not the graph that {home / 'EDITION.json'} says this edition wrote: its references would be "
                          "another edition's under this one's name")
    if man.get("complete") is False:            # what the writer itself found missing
        gaps += [str(w) for w in man.get("why_incomplete") or ["the graph says it is not complete, and not why"]]
    names = named["names"]
    facts = home / "facts" / "facts.jsonl"
    F, twice, beside, body = {}, set(), (man.get("inputs") or {}).get("facts.jsonl"), held(home / "facts" / "facts.jsonl")
    if beside is not None and body is None:
        raise Refused(f"{facts} is not there, and this graph was written beside it: which module, file and tier a declaration has "
                      "is not known, and a selection by module would find nothing and call that nothing")
    if body is not None and beside is not None and sha(body) != beside:
        raise Refused(f"{facts} is not the file this graph was written beside: which module, file and tier a declaration has "
                      "would be read from other facts than its references")
    if body is not None and beside is not None:  # facts the graph does not name are not read
        for line in body.split(b"\n"):
            if line.strip():
                r = json.loads(line)
                was = F.setdefault(r["name"], r)
                if was is not r and any(was.get(k) != r.get(k) for k in ("module", "file", "tier", "kind")):
                    twice.add(r["name"])         # which of two rows is the declaration's is not for the order to say
    outside = named.get("outside")              # an edition written before the graph carried it does not say
    rows = []
    for i, n in enumerate(names):
        r, kind, standing_ = {} if n in twice else F.get(n) or {}, named["kind"][i], named["standing"][i]
        module = r.get("module") if isinstance(r.get("module"), str) and r["module"].strip() else None
        rows.append({"kind": r.get("kind") or (None if kind is None else named["kinds"][kind]), "module": module, "file": r.get("file"),
                     "tier": r.get("tier") or ("foundation" if standing_ is not None and named["standings"][standing_] == "adopted" else None),
                     "line": r.get("line"), "end": r.get("end"), "digest": (r.get("digests") or {}).get("closure"),
                     "private": bool(r.get("private")), "size": r.get("size"), "outside": outside[i] if outside else None})
    out = []
    for es in used["uses"]:
        j, row = 0, {}
        for step, b in zip(es[::2], es[1::2]):
            j += step
            row[j] = b
        out.append(row)
    if len(out) != len(names):
        raise Refused(f"{there} has {len(names)} names and {len(out)} rows of uses")
    pop, lay = man.get("population") or {}, man.get("layers") or {}
    cov = doc.get("coverage") or {}
    without = [n for n in names if n not in F]
    unplaced = sum(1 for r in rows if r["module"] is None)
    if unplaced:                                # a selection by module would leave them out and call the rest everything
        gaps.append(f"{unplaced} of {len(names)} declarations have no module in this edition's facts"
                    + (f" ({len(twice)} have two rows that disagree)" if twice else "") + (", which this graph does not name" if beside is None else "")
                    + ": a selection by module does not see them, and nothing here says where they are")
    about = {"from": "edition", "revision": doc.get("revision"), "foundation": doc.get("foundation_build"),
             "sources": doc.get("sources"), "built_at": doc.get("built_at"), "outputs": doc.get("outputs"), "view": man["view"],
             "facts": beside,
             "units": (pop.get("units_read") or 0) + len(pop.get("units_left_out") or {}) if "units_read" in pop else cov.get("files"),
             "units_left_out": pop.get("units_left_out") or {u: "not compiled" for u in cov.get("not_compiled") or ()},
             "generated_parts_without_an_owner": pop.get("generated_parts_without_an_owner") or {},
             "layers": "exact" if lay.get("exact") else "approximate", "gaps": gaps,
             "limits": [*(lay.get("limits") or ([] if lay.get("exact") else ["the edition's graph does not say that its layers are exact"])),
                        *([f"{len(without)} declarations have no facts in this edition: their module, file and tier are not known here"] if without and F else []),
                        *(["this graph names no facts: module, file and tier are not known, and --in can select by name only"] if not F else []),
                        *([f"{pop['names_declared_twice']} names are declared twice, and stand once here"] if pop.get("names_declared_twice") else [])]}
    g = Graph(names, rows, out, about)
    wrote = (man.get("inputs") or {}).get("references")
    if identity(g)["digest"] != wrote:
        raise Refused(f"the references read from {there} are not the ones it was written from ({g.about['digest']} here, {wrote} there)")
    return g


def load(where=None):
    import finder
    index = finder.DUMP / "INDEX.json"
    if where == "dump" and index.is_file() or where is None and index.is_file() and \
            all(u["state"] != "not built" for u in tree.read_json(index)["units"].values()):
        return from_dump(finder.DUMP)            # by itself only when it is of the whole population
    if where == "dump":
        raise Refused(f"no dump at {finder.DUMP}: tree.py build, then finder.py dump")
    if where in (None, "edition"):
        if not EDITION.is_dir():
            raise Refused("no whole dump here and no edition is served here")
        return from_edition(EDITION.resolve())
    home = pathlib.Path(where).resolve()        # resolved once, before it is asked what it is
    return from_dump(home) if (home / "INDEX.json").is_file() else from_edition(home)


def identity(g):
    """What the answer is of, small enough to stand in every one, and a digest of the graph itself."""
    if "digest" not in g.about:
        h = hashlib.sha256()
        for n in sorted(g.at):
            es = g.out[g.at[n]]
            h.update(json.dumps([n, sorted((g.names[j], b) for j, b in es.items())]).encode())
        g.about["digest"] = h.hexdigest()[:32]
    keys = ("from", "revision", "checkout", "sources", "foundation", "built_at", "digest", "facts", "layers")
    return {k: g.about[k] for k in keys if g.about.get(k)}


def bound(g, tools, **more):
    """What a result rests on, as a flat map of name to digest: the population as read, the Lean files, the compiled foundation
    and Lean, the programs that decide, and whatever else the caller names.  A thing not named here was not observed."""
    ident = tree.lean_env()[2]
    keys = {"population": identity(g)["digest"], "lean files": tree.digest_obj(tree.source_hashes(tree.ROOT, tree.graph()[0])),
            "foundation": tree.digest_obj([ident["build_id"], ident["pins"]]), "lean": tree.digest(ident["lean"]),
            **{f"tool {n}": tree.file_sha(HERE / n) for n in sorted({*tools, *READERS})}, **{k: tree.digest_obj(v) for k, v in more.items()}}
    return keys


def changed(was, now):
    """The names whose digest is another now, or that only one of the two has.  An absent key is never read as unchanged."""
    return sorted(k for k in was.keys() | now.keys() if was.get(k) != now.get(k))


def standing(g, names=()):
    """(complete, reasons): what may be missing from an answer over this graph."""
    why = []
    if g.about["units_left_out"]:
        why.append(f"{len(g.about['units_left_out'])} units were not read, and their references are unknown")
    if g.about["layers"] != "exact":
        why += g.about["limits"][:1]
    why += g.about.get("gaps") or []
    return not why, why


def freshness(g):
    """Whether the checkout's Lean is the Lean the graph was read from."""
    try:
        import refresh
        now = refresh.sources() if g.about["from"] == "edition" else None
        if now is None:
            files = tree.graph()[0]
            now = tree.digest_obj(tree.source_hashes(tree.ROOT, files))
        same = now == g.about.get("sources")
        return {"checkout_is_what_was_read": same, **({} if same else {"why": "the Lean files here are not the ones this graph was read from"})}
    except (OSError, SystemExit, KeyError) as e:
        return {"checkout_is_what_was_read": None, "why": f"not decided: {e}"}


# -- selections and labels

def under(name, selector):
    return name == selector or name.startswith(selector + ".")


def matcher(selectors):
    def match(g, i):
        r = g.rows[i]
        return any(under(g.names[i], s) or under(r["module"] or "", s) for s in selectors)
    return match


def labels_of(g, spec):
    """{label: set of nodes}, from selectors; a selector that matches nothing is reported, never ignored."""
    if not isinstance(spec, dict) or not all(isinstance(v, list) and all(isinstance(s, str) for s in v) for v in spec.values()):
        raise Refused('labels are {"label": ["Module.Prefix", "A.declaration", …], …}')
    below = collections.defaultdict(set)
    for i, n in enumerate(g.names):
        for whole in (n, g.rows[i]["module"] or ""):
            below[whole].add(i)
            for p in prefixes(whole):
                below[p].add(i)
    out = {k: set().union(*(below.get(s, set()) for s in v)) if v else set() for k, v in spec.items()}
    empty = sorted(f"{k}: {s}" for k, v in spec.items() for s in v if s not in below)
    many = collections.Counter(i for v in out.values() for i in v)
    about = {"sizes": {k: len(v) for k, v in out.items()}, "bearing_several": sum(1 for c in many.values() if c > 1),
             "bearing_none": len(g.names) - len(many), **({"selectors_matching_nothing": empty} if empty else {})}
    return out, about


# -- routes

def order_of(adj):
    """A topological order (sources first), or None where there is a cycle."""
    deg = [0] * len(adj)
    for es in adj:
        for j in es:
            deg[j] += 1
    ready = collections.deque(i for i, d in enumerate(deg) if not d)
    out = []
    while ready:
        i = ready.popleft()
        out.append(i)
        for j in adj[i]:
            deg[j] -= 1
            if not deg[j]:
                ready.append(j)
    return out if len(out) == len(adj) else None


def acyclic(adj):
    """The graph less the edges inside its cycles (mutual blocks), and those edges."""
    if order_of(adj) is not None:
        return adj, []
    import families
    comp = {}
    for k, c in enumerate(families.sccs(len(adj), adj)):
        for i in c:
            comp[i] = k
    dropped = [(i, j) for i, es in enumerate(adj) for j in es if comp[i] == comp[j]]
    return [[j for j in es if comp[i] != comp[j]] for i, es in enumerate(adj)], dropped


def reach(adj, start):
    """{node: (distance, node it was reached from)}."""
    seen = {i: (0, None) for i in start}
    work = collections.deque(sorted(start))
    while work:
        i = work.popleft()
        for j in adj[i]:
            if j not in seen:
                seen[j] = (seen[i][0] + 1, i)
                work.append(j)
    return seen


def back(seen, i):
    path = [i]
    while seen[path[-1]][1] is not None:
        path.append(seen[path[-1]][1])
    return path[::-1]


def count_routes(adj, start, goal):
    """How many routes lead from a node of `start` to one of `goal` (exact), or None with a cycle."""
    order = order_of(adj)
    if order is None:
        return None
    ways = [0] * len(adj)
    for i in start:
        ways[i] = 1
    for i in order:
        if ways[i]:
            for j in adj[i]:
                ways[j] += ways[i]
    return sum(ways[i] for i in goal)


def smallest_cut(adj, start, goal, keep=()):
    """A smallest set of nodes, none in start, goal or keep, whose removal leaves no route; and as many routes that
    share none of them, which proves it smallest.  None when no such set exists, with a route that shows it."""
    start, goal, keep = set(start), set(goal), set(keep)
    if start & goal:
        i = min(start & goal)
        return None, [[i]]
    fixed = start | goal | keep
    within = reach([[j for j in es if j in fixed] if i in fixed else [] for i, es in enumerate(adj)], start)
    if goal & set(within):                      # a route through nothing that may be removed: no set separates, and it shows it
        path = [min(goal & set(within), key=lambda i: (within[i][0], i))]
        while within[path[-1]][1] is not None:
            path.append(within[path[-1]][1])
        return None, [path[::-1]]
    n = len(adj)
    INF = n + 1                                 # every route now passes a node of capacity 1, so no flow reaches it
    near = reach(adj, start)
    rev = [[] for _ in range(n)]
    for i in near:
        for j in adj[i]:
            rev[j].append(i)
    far = reach(rev, goal & set(near))
    nodes = sorted(set(near) & set(far))
    if not nodes:
        return [], []
    S, T = 2 * n, 2 * n + 1
    cap = collections.defaultdict(dict)

    def edge(a, b, c):
        cap[a][b] = cap[a].get(b, 0) + c
        cap[b].setdefault(a, 0)
    alive = set(nodes)
    for i in nodes:
        edge(2 * i, 2 * i + 1, INF if i in start or i in goal or i in keep else 1)
        for j in adj[i]:
            if j in alive:
                edge(2 * i + 1, 2 * j, INF)
        if i in start:
            edge(S, 2 * i, INF)
        if i in goal:
            edge(2 * i + 1, T, INF)
    flow = collections.defaultdict(int)
    total = 0
    while True:
        seen = {S: None}
        work = collections.deque([S])
        while work and T not in seen:
            a = work.popleft()
            for b in sorted(cap[a]):
                if cap[a][b] > 0 and b not in seen:
                    seen[b] = a
                    work.append(b)
        if T not in seen:
            break
        path = [T]
        while seen[path[-1]] is not None:
            path.append(seen[path[-1]])
        path.reverse()
        push = min(cap[a][b] for a, b in zip(path, path[1:]))
        for a, b in zip(path, path[1:]):
            cap[a][b] -= push
            cap[b][a] += push
            if flow[(b, a)] >= push:
                flow[(b, a)] -= push
            else:
                flow[(a, b)] += push - flow.pop((b, a), 0)
        total += push
        if total > n:
            raise SystemExit("more routes than nodes that may be removed: a defect of this program")
    cut = sorted(i for i in nodes if 2 * i in seen and 2 * i + 1 not in seen)
    routes = []
    for _ in range(total):
        at, path = S, []
        while at != T:
            nxt = next(b for b in sorted(cap[at]) if flow.get((at, b), 0) > 0)
            flow[(at, nxt)] -= 1
            if nxt != T and nxt % 2 == 0:
                path.append(nxt // 2)
            at = nxt
        routes.append(path)
    return cut, routes


def passes_all(adj, start, goal):
    """The nodes that lie on every route from start to goal: each one alone is a cut."""
    order = order_of(adj)
    if order is None:
        return None
    a, b = [0] * len(adj), [0] * len(adj)
    for i in start:
        a[i] = 1
    for i in order:
        if a[i]:
            for j in adj[i]:
                a[j] += a[i]
    for i in reversed(order):
        b[i] = (1 if i in goal else 0) + sum(b[j] for j in adj[i])
    total = sum(a[i] for i in goal)
    return [i for i in order if a[i] and b[i] and i not in start and i not in goal and a[i] * b[i] == total] if total else []


def together(adj, adj_users, factors):
    """What rests on every one of `factors`: (members, minimal members, each factor with all that rests on it).
    A factor that rests on the others is a member.  Whatever uses a member is a member, so a member is minimal exactly when
    every member it rests on rests on it in turn: where no declarations refer to each other, when nothing it names is one.
    Members that refer to each other are minimal together or not at all.  Every member is minimal or rests on a minimal one."""
    rests = {f: set(reach(adj_users, [f])) for f in factors}
    members = set.intersection(*rests.values())
    least = {m for m in members if not any(j in members for j in adj[m])}
    rest = members - least
    if rest and order_of([[j for j in adj[i] if j in rest] if i in rest else [] for i in range(len(adj))]) is None:
        import families                           # some members name each other: take them a block at a time
        block = {}
        for k, c in enumerate(families.sccs(len(adj), [[j for j in adj[i] if j in members] if i in members else [] for i in range(len(adj))])):
            for i in c:
                block[i] = k
        low = set(block.values()) - {block[m] for m in members for j in adj[m] if j in members and block[j] != block[m]}
        least = {m for m in members if block[m] in low}
    return members, least, rests


def around(adj_users, start, without):
    """What still rests on `start` when `without` may not be passed: the users reached on routes that avoid it."""
    seen = {start}
    work = collections.deque([start])
    while work:
        i = work.popleft()
        for j in adj_users[i]:
            if j not in seen and j != without:
                seen.add(j)
                work.append(j)
    return seen


def gates(adj, adj_users, goal):
    """For everything that rests on `goal`, its gate: the nearest declaration that every one of its routes to `goal`
    passes, and `goal` itself where no one declaration stands on all of them.  Returns ({user: gate}, the users with `goal`
    last, each after everything it is the gate of).  The chain of gates from a user is every declaration all of its routes
    pass, nearest first.  (Immediate dominators, the routes read from the goal outward; cycles are allowed.)"""
    order, seen, stack = [], {goal}, [(goal, iter(adj_users[goal]))]
    while stack:
        i, it = stack[-1]
        for j in it:
            if j not in seen:
                seen.add(j)
                stack.append((j, iter(adj_users[j])))
                break
        else:
            order.append(i)
            stack.pop()
    num = {i: k for k, i in enumerate(order)}
    gate = {goal: goal}
    changed = True
    while changed:
        changed = False
        for i in reversed(order[:-1]):
            new = None
            for p in adj[i]:
                if p not in gate:
                    continue
                if new is None:
                    new = p
                    continue
                q = p
                while q != new:
                    while num[q] < num[new]:
                        q = gate[q]
                    while num[new] < num[q]:
                        new = gate[new]
            if gate.get(i) != new:
                gate[i], changed = new, True
    return gate, order


def ancestry(adj):
    """For each node everything it rests on, by one step or more, as the bits of an integer: (bits, the bit of each node,
    the node of each bit).  Bits are given so that what a node rests on comes before it.  Nodes that refer to each other
    rest on each other and on themselves."""
    import families
    n = len(adj)
    comps = families.sccs(n, adj)
    pos, at = [0] * n, []
    for c in comps:
        for i in sorted(c):
            pos[i] = len(at)
            at.append(i)
    bits = [0] * n
    for c in comps:
        inside, own = set(c), 0
        for i in c:
            for j in adj[i]:
                if j not in inside:
                    own |= bits[j] | 1 << pos[j]
        if len(c) > 1 or c[0] in adj[c[0]]:
            for i in c:
                own |= 1 << pos[i]
        for i in c:
            bits[i] = own
    return bits, pos, at


def members(b, at):
    """The nodes of a set of bits."""
    out = []
    while b:
        low = b & -b
        out.append(at[low.bit_length() - 1])
        b ^= low
    return out


def closing(bits, pos, at, s):
    """What a set of declarations would have to hold as well to be all that something rests on: (those of it that rest
    on something outside it, what is outside)."""
    open_, lack = [], 0
    for x in members(s, at):
        out = bits[x] & ~s
        if out:
            open_.append(x)
            lack |= out
    return open_, lack


def tops(bits, pos, at, s):
    """The members of a set that no member outside their own group rests on: (one for each group, whether the set is
    exactly they and what they rest on, {the one: the others of its group}).  A group is members that rest on each
    other; a member that rests on nothing that rests on it is a group by itself."""
    below, ms, group = 0, members(s, at), {}
    for x in ms:
        own = 1 << pos[x]
        if bits[x] & own:                        # it rests on itself: with everything it rests on that rests on the same
            for y in members(bits[x] & s, at):
                if bits[y] == bits[x]:
                    own |= 1 << pos[y]
        group[x] = own
        below |= bits[x] & ~own
    top, mates, given, taken = [], {}, 0, 0
    for x in ms:
        if below >> pos[x] & 1 or taken >> pos[x] & 1:
            continue
        top.append(x)
        taken |= group[x]
        given |= bits[x] | 1 << pos[x]
        if group[x] != 1 << pos[x]:
            mates[x] = [y for y in members(group[x], at) if y != x]
    return top, given == s, mates


# -- words over labels

def word_route(adj, letters, sets, mode):
    """A shortest route realizing the word in this mode, as [(node, letter index or None)], or None."""
    k = len(letters)
    first = sets[letters[0]]
    start = [(i, 0) for i in sorted(first)]
    seen = {s: None for s in start}
    work = collections.deque(start)
    while work:
        s = work.popleft()
        i, at = s
        got, fresh = (at, True) if at >= 0 else (~at, False)      # ~at: past letter at, on a node between
        if got == k - 1 and fresh:
            path = [s]
            while seen[path[-1]] is not None:
                path.append(seen[path[-1]])
            return [(i, a if a >= 0 else None) for i, a in reversed(path)]
        for j in adj[i]:
            nxt = []
            if j in sets[letters[got + 1]]:
                nxt.append((j, got + 1))
            if mode == "stuttering" and j in sets[letters[got]]:
                nxt.append((j, ~got))
            if mode == "gapped":
                nxt.append((j, ~got))
            for t in nxt:
                if t not in seen:
                    seen[t] = s
                    work.append(t)
    return None


def word_count(adj, order, letters, sets, mode):
    """Exact numbers: routes for `contiguous`; for the other modes the ways to read the word off a route."""
    if order is None:
        return None
    k = len(letters)
    here = [None] * len(adj)
    total = 0
    pos = {}
    for i in order:
        cur = here[i] or [0] * (2 * k)
        if i in sets[letters[0]]:
            cur[0] += 1
        total += cur[k - 1]
        pos[i] = cur
        if not any(cur):
            continue
        for j in adj[i]:
            to = here[j]
            if to is None:
                to = here[j] = [0] * (2 * k)
            for got in range(k - 1):
                ways = cur[got] + cur[k + got]
                if not ways:
                    continue
                if j in sets[letters[got + 1]]:
                    to[got + 1] += ways
                if mode == "gapped" or mode == "stuttering" and j in sets[letters[got]]:
                    to[k + got] += ways
        here[i] = None
    return total


def most_repeats(adj, order, letters, sets, mode):
    """The most times the word is completed end to end along one route, with that route: the last letter of one
    round is followed by the first letter of the next.  A word that is to come round (A B, A B, …) is given once."""
    if order is None:
        return None, []
    k = len(letters)
    best = [dict() for _ in adj]              # node -> {state: (letters read, previous (node, state))}
    top = (0, None)
    for i in order:
        cur = best[i]
        if i in sets[letters[0]] and cur.get(0, (0,))[0] < 1:
            cur[0] = (1, None)
        for state, (n, _) in cur.items():
            if state >= 0 and n > top[0]:
                top = (n, (i, state))
        for state, (n, _) in cur.items():
            got = state if state >= 0 else ~state
            nx = (got + 1) % k
            for j in adj[i]:
                for t, m in (((nx, n + 1),) if j in sets[letters[nx]] else ()) + \
                        (((~got, n),) if mode == "gapped" or mode == "stuttering" and j in sets[letters[got]] else ()):
                    if best[j].get(t, (0,))[0] < m:
                        best[j][t] = (m, (i, state))
    n, at = top
    path = []
    while at is not None:
        i, state = at
        path.append((i, state if state >= 0 else None))
        at = best[i][state][1]
    return n // k, path[::-1]


def returns(adj, order, inside):
    """Returns to a set of nodes: how many first returns (pairs of ends joined by a route that leaves and comes
    back without meeting the set between), a shortest one, a longest one, and the most made along one route."""
    if order is None:
        return None
    n = len(adj)
    bit = {i: 1 << k for k, i in enumerate(sorted(inside))}
    meets, near = [0] * n, [None] * n          # of a node outside the set: what it first meets there, and the nearest
    for i in reversed(order):
        if i in inside:
            continue
        for j in adj[i]:
            if j in inside:
                meets[i] |= bit[j]
                near[i] = (1, j)
            else:
                meets[i] |= meets[j]
                if near[j] and (near[i] is None or near[j][0] + 1 < near[i][0]):
                    near[i] = (near[j][0] + 1, j)
    pairs, ends, shortest = 0, 0, None
    for s in sorted(inside):
        got = 0
        for j in adj[s]:
            if j not in inside and meets[j]:
                got |= meets[j]
                if shortest is None or near[j][0] + 1 < shortest[0]:
                    path = [s, j]
                    while path[-1] not in inside:
                        path.append(near[path[-1]][1])
                    shortest = (len(path) - 1, path)
        pairs += got.bit_count()
        ends |= got
    # along one route: (returns made, steps) maximized, with the state "inside" or "away since a visit"
    best = [None] * n
    long_ = [None] * n                         # longest excursion now away: (steps, previous node)
    top, far = (0, None), (0, None)
    prev = {}
    for i in order:
        if i in inside:
            here = best[i] or (0, None)
            state = (here[0], True)
            prev[i] = here[1]
            if here[0] > top[0]:
                top = (here[0], i)
        else:
            if best[i] is None:
                continue
            state = (best[i][0], False)
            prev[i] = best[i][1]
        for j in adj[i]:
            gain = state[0] + (1 if j in inside and not state[1] else 0)
            if best[j] is None or best[j][0] < gain:
                best[j] = (gain, i)
    for i in order:
        if i in inside:
            if long_[i] is not None and long_[i][0] > 1 and long_[i][0] > far[0]:
                far = (long_[i][0], i)
            out = 0
        elif long_[i] is None:
            continue
        else:
            out = long_[i][0]
        for j in adj[i]:
            if j in inside and i in inside:
                continue
            if long_[j] is None or long_[j][0] < out + 1:
                long_[j] = (out + 1, i)

    def walk(i, table):
        path = [i]
        while table(path[-1]) is not None:
            path.append(table(path[-1]))
        return path[::-1]
    longest = []
    if far[1] is not None:
        path = [far[1], long_[far[1]][1]]
        while path[-1] not in inside:
            path.append(long_[path[-1]][1])
        longest = path[::-1]
    return {"first_returns": pairs, "returned_to": ends.bit_count(), "shortest": shortest[1] if shortest else [],
            "longest": longest, "most": top[0], "most_route": walk(top[1], lambda i: prev.get(i)) if top[1] is not None else []}


# -- controls

def levels(adj):
    order = order_of(adj)
    lev = [0] * len(adj)
    for i in reversed(order or []):
        lev[i] = 1 + max((lev[j] for j in adj[i]), default=-1)
    return lev


def dealt(g, adj, sets, how, rng):
    """The labels dealt again, each declaration's set of labels moving as one, so overlaps are kept:
      declaration  among all declarations
      level        among declarations at the same height (the longest chain below them), so depth is kept
      module       among modules, a module's pattern going to a module of the nearest size, so clustering is kept"""
    bears = [frozenset(k for k, v in sets.items() if i in v) for i in range(len(adj))]
    n = len(adj)
    new = [frozenset()] * n
    if how == "module":
        mods = collections.defaultdict(list)
        for i in range(n):
            mods[g.rows[i]["module"]].append(i)
        by_size = sorted(mods, key=lambda m: (len(mods[m]), m or ""))
        for at in range(0, len(by_size), 20):             # blocks of twenty modules of nearly one size
            block = by_size[at:at + 20]
            to = block[:]
            rng.shuffle(to)
            for a, b in zip(block, to):
                src, dst = mods[a], mods[b]
                for k, i in enumerate(dst):
                    new[i] = bears[src[k * len(src) // len(dst)]]
    else:
        groups = collections.defaultdict(list)
        lev = levels(adj) if how == "level" else [0] * n
        for i in range(n):
            groups[lev[i]].append(i)
        for ids in groups.values():
            src = ids[:]
            rng.shuffle(src)
            for i, j in zip(ids, src):
                new[i] = bears[j]
    out = {k: set() for k in sets}
    for i, b in enumerate(new):
        for k in b:
            out[k].add(i)
    return out


# -- commands

def page(items, a):
    """One page of a complete list, and where the next starts; with --out the whole of it goes to a file."""
    total = len(items)
    if a.out:
        path = pathlib.Path(a.out)
        path.parent.mkdir(parents=True, exist_ok=True)
        text = "".join(json.dumps(x, ensure_ascii=False, sort_keys=True) + "\n" for x in items)
        path.write_text(text, encoding="utf-8")
        return {"count": total, "written": a.out, "sha256": hashlib.sha256(text.encode()).hexdigest()}
    lo, hi = max(0, a.offset), max(0, a.offset) + max(1, a.limit)
    return {"count": total, "offset": lo, "shown": len(items[lo:hi]), "next_offset": hi if hi < total else None, "items": items[lo:hi]}


def shown(g, path):
    return [{"name": g.names[i], **({"letter": a} if a is not None else {})} if isinstance(p, tuple) else g.names[p]
            for p in path for i, a in [p if isinstance(p, tuple) else (p, None)]]


def edges_on(g, path, reverse):
    ids = [p[0] if isinstance(p, tuple) else p for p in path]
    out = []
    for a, b in zip(ids, ids[1:]):
        bits = (g.into if reverse else g.out)[a][b]
        out.append(g.layers_of(bits)["layers"])
    return out


def route(g, path, reverse):
    """A route as its declarations with the layers of the edge to each next one; checked edge by edge as written."""
    if not path:
        return None
    return {"length": len(path) - 1, "declarations": shown(g, path), "layers": edges_on(g, path, reverse)}


def cmd_coverage(g, a):
    layer, via = collections.Counter(), collections.Counter()
    for es in g.out:
        for b in es.values():
            for x in LAYERS:
                layer[x] += bool(b & BIT[x])
                via[x] += bool(b & BIT[x] * VIA)
    adj = g.view()
    _, dropped = acyclic(adj)
    ok, why = standing(g)
    left = g.about["units_left_out"]
    return {"complete": ok, "why_not": why, "population": {"declarations": len(g.names),
            "by_tier": dict(collections.Counter(r["tier"] for r in g.rows)), "by_kind": dict(collections.Counter(r["kind"] for r in g.rows)),
            "units": g.about.get("units"), "units_left_out": len(left), "left_out": dict(sorted(left.items())[:50])},
            "edges": {"pairs": sum(len(es) for es in g.out), "by_layer": dict(layer),
                      "only_through_generated_parts": {**via, "pairs": sum(1 for es in g.out for b in es.values() if not b & 7)}},
            "uses_nothing_in_the_population": sum(1 for es in g.out if not es),
            "used_by_nothing_in_the_population": sum(1 for es in g.into if not es),
            "references_outside_not_followed": None if any(r.get("outside") is None for r in g.rows) else sum(r["outside"] for r in g.rows),
            "edges_inside_cycles": len(dropped), "limits": g.about.get("limits", []), "freshness": freshness(g)}


def cmd_trace(g, a):
    i, reverse = g.find(a.name), a.cmd == "used-by"
    adj = g.view(a.layers, a.direct_only, reverse)
    inside = matcher(a.inside) if a.inside else None
    side = g.into if reverse else g.out
    items = []
    if a.transitive:
        seen = reach(adj, [i])
        for j, (d, frm) in seen.items():
            if j != i:
                items.append({**g.said(j), "distance": d, "through": g.names[frm] if frm != i else None})
        items.sort(key=lambda x: (x["distance"], x["name"]))
    else:
        items = sorted(({**g.said(j), **g.layers_of(side[i][j])} for j in adj[i]), key=lambda x: x["name"])
    whole = len(items)
    if inside:
        items = [x for x in items if inside(g, g.at[x["name"]])]
    ok, why = standing(g)
    res = {"name": g.names[i], "direction": a.cmd, "transitive": a.transitive, "complete": ok, "why_not": why,
           "outside_the_population": g.rows[i].get("outside"), **page(items, a)}
    if inside:
        res["in"], res["count_everywhere"] = a.inside, whole
    if not items:
        res["nothing"] = ("there is something, but outside the scope given" if whole else
                          "there is something in another layer, or only through generated parts" if side[i] else
                          "nothing in this population does" if ok else "nothing was found, and the reading is not complete")
    return res


def cmd_export(g, a):
    if not a.out:
        raise Refused("export needs --out")
    adj = g.view(a.layers, a.direct_only)
    items = [{"from": g.names[i], "to": g.names[j], **g.layers_of(g.out[i][j])} for i in sorted(range(len(adj)), key=lambda i: g.names[i])
             for j in sorted(adj[i], key=lambda j: g.names[j])]
    ok, why = standing(g)
    return {"complete": ok, "why_not": why, **page(items, a)}


def ends(g, a):
    A, B = ({i for i in range(len(g.names)) if matcher([s])(g, i)} if s not in g.at else {g.at[s]} for s in (a.a, a.b))
    for s, x in ((a.a, A), (a.b, B)):
        if not x:
            g.find(s)
    return A, B


def cmd_path(g, a):
    A, B = ends(g, a)
    keep = matcher(a.all_in) if a.all_in else None
    adj = g.view(a.layers, a.direct_only, a.reverse, None if keep is None else lambda i: i in A or i in B or keep(g, i))
    ok, why = standing(g)
    seen = reach(adj, A)
    hit = [i for i in B if i in seen]
    res = {"from": a.a, "to": a.b, "from_declarations": len(A), "to_declarations": len(B), "complete": ok, "why_not": why, "exists": bool(hit)}
    if hit:
        best = min(hit, key=lambda i: (seen[i][0], g.names[i]))
        plain, dropped = acyclic(adj)
        res.update(shortest=route(g, back(seen, best), a.reverse), routes=str(count_routes(plain, A, B)),
                   **({"routes_leave_out_edges_inside_cycles": len(dropped)} if dropped else {}))
    else:
        other = [i for i in A if i in reach(adj, B)]
        res["nothing"] = "no route in this direction" + ("; there is one the other way" if other else ", nor the other way")
    return res


def cmd_cut(g, a):
    A, B = ends(g, a)
    adj, dropped = acyclic(g.view(a.layers, a.direct_only, a.reverse))
    keep = {i for i in range(len(g.names)) if matcher(a.keep)(g, i)} if a.keep else set()
    cut, routes = smallest_cut(adj, A, B, keep)
    ok, why = standing(g)
    res = {"from": a.a, "to": a.b, "complete": ok, "why_not": why, **({"edges_inside_cycles_left_out": len(dropped)} if dropped else {})}
    if cut is None:
        return {**res, "cut": None, "nothing": "no set of other declarations separates them: this route has none that may be removed",
                "route": route(g, routes[0], a.reverse)}
    if not routes:
        return {**res, "cut": [], "nothing": "there is no route to cut"}
    gone = set(cut)
    without = [[] if i in gone else [j for j in es if j not in gone] for i, es in enumerate(adj)]
    left = set(reach(without, A)) & B
    if left or len(cut) != len(routes):
        raise SystemExit("the cut found does not separate, or is not proved smallest: a defect of this program")
    return {**res, "cut": [g.said(i) for i in cut], "size": len(cut), "checked": "removing it leaves no route; as many routes share none of its kind of declaration",
            "disjoint_routes": [route(g, r, a.reverse) for r in routes[:a.limit]],
            "on_every_route": [g.names[i] for i in passes_all(adj, A, B) or []],
            "means": "these dependencies pass there. It does not say that the mathematics must"}


def cmd_joint(g, a):
    """Who rests on all of several declarations at once, and whether one declaration stands for that."""
    if len(set(a.names)) < 2:
        raise Refused("joint takes two or more different declarations")
    factors = list(dict.fromkeys(g.find(n) for n in a.names))        # two names of one declaration are one factor
    if len(factors) < 2:
        raise Refused("joint takes two or more different declarations: these names are one")
    adj, users = g.view(a.layers, a.direct_only), g.view(a.layers, a.direct_only, reverse=True)
    members, least, rests = together(adj, users, factors)
    ok, why = standing(g)
    res = {"factors": [g.names[f] for f in factors], "complete": ok, "why_not": why, "together": len(members),
           "on_it_and_not_on_all": {g.names[f]: len(rests[f] - members) for f in factors},
           "alone": {g.names[f]: len(rests[f].difference(*(rests[x] for x in factors if x != f))) for f in factors}}
    if not members:
        return {**res, "nothing": "nothing in this population rests on all of them" if ok else "nothing was found, and the reading is not complete"}
    carried = {m: set(reach(users, [m])) for m in least}          # all of them members
    order = sorted(least, key=lambda m: (-len(carried[m]), g.names[m]))
    rows = []
    for m in order[:a.minimal]:
        row = {**g.said(m), "carries": len(carried[m]), "is_a_factor": m in factors}
        past = {}
        for f in factors:
            if f != m:
                past[g.names[f]] = len((around(users, f, m) & carried[m]) - {m})
        row["of_those_reach_a_factor_without_it"] = past
        mates = sorted(g.names[x] for x in least if x != m and x in carried[m] and m in carried[x])
        if mates:
            row["rests_on_and_is_rested_on_by"] = mates      # they refer to each other, and are minimal together
        rows.append(row)
    one = order[0] if len(carried[order[0]]) == len(members) else None
    res.update(minimal_members=len(least), minimal=rows,
               one_declaration_with_exactly_these_users=None if one is None else g.names[one],
               means="`together` is what a rule against using all the factors at once would bar; `alone` rests on that factor and on no "
                     "other, and `on_it_and_not_on_all` also counts what rests on some of the others. Barring one declaration bars the same "
                     "declarations today only where `one_declaration_with_exactly_these_users` names it, and that is an equality of "
                     "today's users, not a statement about routes: `of_those_reach_a_factor_without_it` counts users of a minimal "
                     "member that also reach a factor by a route avoiding it, so a new declaration could use the factors together "
                     "without it. Nothing here says what the mathematics needs",
               **page([g.said(m) for m in sorted(members, key=lambda m: g.names[m])], a))
    return res


def cmd_gates(g, a):
    """Which users of a declaration reach it only through one of its other users."""
    goal = g.find(a.name)
    adj, users = g.view(a.layers, a.direct_only), g.view(a.layers, a.direct_only, reverse=True)
    gate, order = gates(adj, users, goal)
    ok, why = standing(g)
    res = {"name": g.names[goal], "complete": ok, "why_not": why, "users": len(order) - 1}
    if a.of:
        v = g.find(a.of)
        if v not in gate or v == goal:
            return {**res, "of": g.names[v], "rests_on_it": False,
                    "nothing": f"{g.names[v]} does not rest on {g.names[goal]} in these layers" if ok else "no route was found, and the reading is not complete"}
        chain, i = [], gate[v]
        while i != goal:
            chain.append(i)
            i = gate[i]
        return {**res, "of": g.names[v], "rests_on_it": True, "uses_it_directly": goal in adj[v], "every_route_passes": [g.said(i) for i in chain],
                **({"and_by_no_other_route": [j for j in adj[v] if j in gate] == [goal]} if goal in adj[v] else {}),
                "means": "every route from the one to the other passes each of these, nearest first, and no other declaration between "
                         "the two is on all of them. An empty list says only that: where it uses the other directly, the direct use "
                         "is a route with nothing between, and `and_by_no_other_route` says whether it is the only one; where it does "
                         "not, it has at least two routes with no declaration between the ends in common"}
    carried = dict.fromkeys(order, 0)
    for i in order[:-1]:
        carried[gate[i]] += carried[i] + 1
    rows = []
    for i in order[:-1]:
        if carried[i] < max(1, a.min) or (a.max is not None and carried[i] > a.max):
            continue
        inside = [j for j in adj[i] if j in gate]
        rows.append({**g.said(i), "carries": carried[i], "its_gate": g.names[gate[i]],
                     **({"uses_it_directly": g.layers_of(g.out[i][goal]), "and_by_no_other_route": inside == [goal]} if goal in adj[i] else {})})
    rows.sort(key=lambda r: (-r["carries"], r["name"]))
    steps = [1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000]
    sizes = [carried[i] for i in order[:-1] if carried[i]]
    res.update(with_a_gate=sum(1 for i in order[:-1] if gate[i] != goal), gates=len(sizes),
               gates_carrying_at_least={str(n): sum(1 for x in sizes if x >= n) for n in steps if any(x >= n for x in sizes)},
               means="a gate carries the users all of whose routes to the named declaration pass it: without the gate, or without its "
                     "own route, they no longer rest on the named declaration at all. `and_by_no_other_route`: the gate's one route is "
                     "its own direct use, in the layers shown, so that use alone carries them. Counts are of today's routes; they do "
                     "not say what the mathematics needs, nor that a different proof exists. --min and --max choose which gates are listed",
               **page(rows, a))
    return res


CORNER = ("this is arithmetic on which declarations each rests on, in the layers shown: it nominates and proves nothing. A set of "
          "declarations that could be all that something rests on does not say that such a statement exists, is true or is "
          "worth writing, and a declaration that rests on exactly that set may be different mathematics")


def cmd_corner(g, a):
    """The fourth corner D = B + C - A of three declarations, on what each rests on."""
    ids = [g.find(n) for n in (a.a, a.b, a.c)]
    if len(set(ids)) < 3:
        raise Refused("corner takes three different declarations")
    adj = g.view(a.layers, a.direct_only)
    bits, pos, at = ancestry(adj)
    A, B, C = (bits[i] for i in ids)
    ok, why = standing(g)
    twice, below = B & C & ~A, A & ~(B | C)
    named = lambda b: sorted(g.names[i] for i in members(b, at))
    res = {"a": g.names[ids[0]], "b": g.names[ids[1]], "c": g.names[ids[2]], "complete": ok, "why_not": why,
           "rests_on": {"a": A.bit_count(), "b": B.bit_count(), "c": C.bit_count(), "all_three": (A & B & C).bit_count()},
           "from_a_to_b": {"gains": (B & ~A).bit_count(), "loses": (A & ~B).bit_count()},
           "from_a_to_c": {"gains": (C & ~A).bit_count(), "loses": (A & ~C).bit_count()},
           "exact": not twice and not below,
           "gained_twice": {"count": twice.bit_count(), "names": named(twice)[:a.show]},
           "lost_twice": {"count": below.bit_count(), "names": named(below)[:a.show]}}
    if not res["exact"] and not a.clamp:
        return {**res, "refused": "B + C - A is not a set of declarations here: what both B and C gain over A would count twice, and what "
                                  "both lose would count below nothing. --clamp reads those as held once and not held, which is a "
                                  "choice of yours and not the operation", "means": CORNER}
    S = (B | C) & ~A | B & C
    open_, lack = closing(bits, pos, at, S)
    top, gives, mates = tops(bits, pos, at, S)
    same = [i for i in range(len(bits)) if bits[i] == S]
    near = sorted(((bits[i] ^ S).bit_count(), g.names[i], i) for i in range(len(bits)) if bits[i] != S)[:a.near]
    res.update(clamped=not res["exact"], support=S.bit_count(), closed=not open_,
               not_closed={"members_resting_on_something_outside": len(open_), "outside": lack.bit_count(), "names_outside": named(lack)[:a.show]},
               nearest_prerequisites=[{**g.said(i), **({"stands_for": sorted(g.names[j] for j in mates[i])} if i in mates else {})}
                                      for i in sorted(top, key=lambda i: g.names[i])][:a.show], nearest_prerequisites_count=len(top),
               they_and_what_they_rest_on_are_all_of_it=gives,
               declarations_resting_on_exactly_this=[{**g.said(i), **({"is": "abc"[ids.index(i)]} if i in ids else {})} for i in same],
               nearest=[{**g.said(i), "lacks": (S & ~bits[i]).bit_count(), "has_more": (bits[i] & ~S).bit_count()} for _, _, i in near])
    if a.check:
        d = g.find(a.check)
        res["check"] = {"d": g.names[d], "rests_on": bits[d].bit_count(), "is_the_corner": bits[d] == S,
                        "lacks": named(S & ~bits[d])[:a.show], "lacks_count": (S & ~bits[d]).bit_count(),
                        "has_more": named(bits[d] & ~S)[:a.show], "has_more_count": (bits[d] & ~S).bit_count()}
    res.update(means=CORNER + ". `closed` false: no declaration can rest on exactly this, and `names_outside` is what it would need as "
                              "well. `nearest_prerequisites` are the members nothing else in the set rests on, one for each group of "
                              "members that rest on each other (`stands_for` gives the others): a declaration with this support names "
                              "one of each, and may name more", **page(named(S), a))
    return res


def cmd_exchange(g, a):
    """Every declaration C to which the difference between A and B applies, and whether a D stands at C's fourth corner."""
    ia, ib = g.find(a.a), g.find(a.b)
    adj = g.view(a.layers, a.direct_only)
    bits, pos, at = ancestry(adj)
    gain, loss = bits[ib] & ~bits[ia], bits[ia] & ~bits[ib]
    ok, why = standing(g)
    res = {"a": g.names[ia], "b": g.names[ib], "complete": ok, "why_not": why, "gains": gain.bit_count(), "loses": loss.bit_count(),
           "gained": sorted(g.names[i] for i in members(gain, at))[:a.show], "lost": sorted(g.names[i] for i in members(loss, at))[:a.show]}
    if not gain and not loss:
        raise Refused(f"{g.names[ia]} and {g.names[ib]} rest on the same declarations in these layers: there is nothing to exchange")
    needs = 0                                   # what the gained ones rest on beyond themselves: C must hold it already
    for x in members(gain, at):
        needs |= bits[x]
    needs &= ~gain
    on_lost = 0                                 # whatever rests on something lost cannot stay
    for i in range(len(bits)):
        if bits[i] & loss:
            on_lost |= 1 << pos[i]
    by = {}
    for i, b in enumerate(bits):
        by.setdefault(b, []).append(i)
    filled, vacant, unclosed, twins = [], [], 0, 0
    for c in range(len(bits)):
        if c in (ia, ib) or bits[c] & gain or loss & ~bits[c]:
            continue
        if bits[c] == bits[ia]:                 # it rests on what A does: its fourth corner is B's own support
            twins += 1
            continue
        kept = bits[c] & ~loss
        if kept & on_lost or needs & ~kept:
            unclosed += 1
            continue
        S = kept | gain
        ds = [d for d in by.get(S, ()) if d != c]
        (filled if ds else vacant).append((c, S, ds))
    rows = [{"c": g.names[c], "d": sorted(g.names[d] for d in ds)} for c, _, ds in filled]
    if a.vacant:
        rows = []
        for c, S, _ in vacant:
            top, gives, mates = tops(bits, pos, at, S)
            rows.append({"c": g.names[c], "would_rest_on": S.bit_count(),
                         "nearest_prerequisites": sorted(g.names[i] for i in top)[:a.show], "nearest_prerequisites_count": len(top),
                         **({"not_all_listed": True} if len(top) > a.show else {}),
                         **({"each_stands_for_others_that_rest_on_each_other": sum(len(v) for v in mates.values())} if mates else {}),
                         "they_and_what_they_rest_on_are_all_of_it": gives})
    rows.sort(key=lambda r: r["c"])
    res.update(places=len(filled) + len(vacant), with_a_fourth_corner=len(filled), without_one=len(vacant),
               where_the_result_could_not_be_all_something_rests_on=unclosed, left_out_resting_on_exactly_what_a_does=twins, listed="without_one" if a.vacant else "with_a_fourth_corner",
               means="C is every declaration that holds all A loses on the way to B and none of what it gains, does not rest on exactly what "
                     "A does, and with the exchange made gives a set something could rest on: those are the `places`. D rests on exactly what C "
                     "does with that exchange made. " + CORNER + ". `without_one` counts places where no declaration has that support; "
                     "--vacant lists them, each with the members of that support nothing else in it rests on (one for each group "
                     "that rest on each other; --show lengthens the list, and `not_all_listed` says when it was cut)", **page(rows, a))
    return res


def route_counts(adj, v, first=None):
    """How many routes lead from `v` to each thing it rests on: ({node: count}, the nodes whose count is not defined
    because a route to them passes declarations that refer to each other).  With `first`, a route's first step is to one
    of those, and its later steps are any in `adj`: a route that comes back to `v` goes on from it by `adj` like from any
    other declaration, and `v` then has a count of its own.  Two declarations are one step however many layers join them."""
    start = v if first is None else -1            # with `first` the routes begin at a place of their own, which nothing returns to
    seen = set(reach(adj, [v])) if first is None else set(reach(adj, first))
    sub = {i: adj[i] for i in seen}
    if first is not None:
        sub[start] = list(first)
    deg = dict.fromkeys(sub, 0)
    for i in sub:
        for j in sub[i]:
            deg[j] += 1
    ways, ready, done = {start: 1}, collections.deque(i for i in sub if not deg[i]), set()
    while ready:                                  # the start is the only source unless v is itself on a cycle
        i = ready.popleft()
        done.add(i)
        for j in sub[i]:
            ways[j] = ways.get(j, 0) + ways.get(i, 0)
            deg[j] -= 1
            if not deg[j]:
                ready.append(j)
    return {i: n for i, n in ways.items() if i in done and i != start}, seen - done      # on a cycle, or below one


def routes_into(adj, adj_users, t):
    """How many routes lead to `t` from each declaration that rests on it, a route ending where it first reaches `t`:
    ({node: count} with `t` itself at 1, those whose count is not defined).  A cycle that no route to `t` passes changes nothing."""
    U = set(reach(adj_users, [t]))
    deg = {i: 0 if i == t else sum(1 for j in adj[i] if j in U) for i in U}
    ways, ready, done = {t: 1}, collections.deque([t]), set()
    while ready:
        j = ready.popleft()
        done.add(j)
        for i in adj_users[j]:
            if i == t:
                continue
            ways[i] = ways.get(i, 0) + ways[j]
            deg[i] -= 1
            if not deg[i]:
                ready.append(i)
    return {i: ways[i] for i in done}, U - done


def at_least(counts, marks=(1, 2, 3, 5, 10, 20, 50, 100, 1000, 10 ** 6)):
    """How many of the counts reach each mark, as far as any does."""
    return {str(k): n for k in marks if (n := sum(1 for c in counts if c >= k))}


def num(n):
    return n if n < 1 << 53 else str(n)


def strata(counts):
    """How many coordinates have a count of 1, of 2, of 3 or 4, of 5 to 8, …"""
    out = collections.Counter()
    for n in counts:
        k = (n - 1).bit_length()
        out["1" if n == 1 else "2" if n == 2 else f"{(1 << k - 1) + 1}-{1 << k}"] += 1
    return dict(sorted(out.items(), key=lambda kv: int(kv[0].split("-")[0])))


NOT_DEFINED = "not defined"


def cmd_counts(g, a):
    """The routes from a declaration to each thing it rests on, as exact counts."""
    v = g.find(a.name)
    adj = g.view(a.layers, a.direct_only)
    first = g.view(a.first, a.direct_only) if a.first else None
    ok, why = standing(g)
    e, unknown = route_counts(adj, v, first and first[v])
    rests_on = len(e.keys() - {v}) + len(unknown - {v})
    if a.inclusive and v not in unknown:
        e[v] = e.get(v, 0) + 1                  # the route of no step, beside any that come back to it
    res = {"name": g.names[v], "complete": ok, "why_not": why, "with_itself": a.inclusive,
           **({"first_step_in": a.first, "later_steps_in": a.layers} if a.first else {}), "rests_on": rests_on,
           "counted": len(e), "not_defined": len(unknown), "not_defined_names": sorted(g.names[i] for i in unknown)[:a.show],
           "routes": num(sum(e.values())), "squares": num(sum(n * n for n in e.values())), "largest": num(max(e.values(), default=0)),
           "by_count": strata(e.values()), "with_at_least": at_least(e.values())}
    if a.other:
        w = g.find(a.other)
        f, unknown2 = route_counts(adj, w, first and first[w])
        if a.inclusive and w not in unknown2:
            f[w] = f.get(w, 0) + 1
        apart = unknown | unknown2              # a coordinate either side has no count for is compared on neither
        here, there = ({i: n for i, n in x.items() if i not in apart} for x in (e, f))
        both, either = here.keys() & there.keys(), here.keys() | there.keys()
        res["with"] = {"name": g.names[w], "counted": len(f), "not_defined": len(unknown2), "routes": num(sum(f.values())),
                       "squares": num(sum(n * n for n in f.values())),
                       "not_compared": len(apart), "not_compared_names": sorted(g.names[i] for i in apart)[:a.show],
                       "both_rest_on": len(both), "either_rests_on": len(either),
                       "inner_product": num(sum(here[i] * there[i] for i in both)), "smaller_counts": num(sum(min(here[i], there[i]) for i in both)),
                       "larger_counts": num(sum(max(here.get(i, 0), there.get(i, 0)) for i in either)),
                       "more_here": num(sum(max(0, here[i] - there.get(i, 0)) for i in here)),
                       "more_there": num(sum(max(0, there[i] - here.get(i, 0)) for i in there)),
                       "same_count": sum(1 for i in both if here[i] == there[i])}
    rows = sorted(({**g.said(i), "routes": num(n), **({"there": NOT_DEFINED if i in unknown2 else num(f.get(i, 0))} if a.other else {})}
                   for i, n in e.items() if n >= a.min), key=lambda r: (-int(r["routes"]), r["name"]))
    res.update(means="`routes` to a declaration is the number of different chains of references that lead to it, in the layers shown; "
                     "written with one prime to a declaration it is that prime's exponent. Two declarations are one step of a chain "
                     "however many layers join them. --layers keeps only steps in those layers, every one; --first keeps only chains "
                     "whose first step is in the layers it names, and the later steps are any in --layers: the two are different "
                     "questions. `with_at_least` counts the declarations reached by at least 1, 2, 3, 5 … chains, and --min lists those. A count says how many ways the text refers, "
                     "not how much the mathematics depends. `not_defined`: a chain there passes declarations that refer to each other, "
                     "and no count is given; sums and products leave those coordinates out, and with --with a coordinate that either "
                     "declaration has no count for is compared on neither side (`not_compared`). `respond` asks something else of a "
                     "ban on routes: a route there ends where it first reaches the declaration, so a cycle beyond it changes nothing, "
                     "while here a declaration below such a cycle has no count", **page(rows, a))
    return res


EVERY = {
    "single-use": "every declaration that exactly one other declaration refers to, with that one. `by_users` counts all the "
                  "declarations by how many refer to them: 0 is where a development ends, and says nothing against the declaration",
    "alike": "every set of two or more declarations that rest on exactly the same declarations, by one step or more. Those that rest "
             "on nothing in the population are counted and not listed. `refer_to_each_other`: the members rest on each other, which "
             "alone makes them alike. `by_routes` divides a set by the exact number of routes to each of those declarations (the rows "
             "`score` gives): one number is a set alike in that too, several are how many members share each row, and `null` is a set "
             "whose routes pass declarations that refer to each other. `modules` counts the modules that are known",
    "together": "every pair of declarations that at least --at-least declarations refer to directly, both at once, and that no one "
                "declaration stands for: `rest_on_both` counts what rests on both by any route, and no declaration has exactly those "
                "as itself and its users (`joint X Y` gives the rest). `never_apart`: whatever refers to one directly refers to the "
                "other. Pairs where one rests on the other, or that one declaration stands for, are counted and not listed. "
                "`by_how_many_refer_to_both` is the exact count for each number from --at-least, before and after those two; "
                "with --at-least 1 every pair some declaration refers to together is in it, and `referred_to_together_by_fewer` are the pairs none does",
    "address": "every namespace none of whose declarations is in a module of its own place: the first --depth parts of the "
               "namespace, after the root, are compared with the same parts of each module's path after its package. Only the highest such "
               "namespace is listed, with every declaration of it and where they are. What is named under a declaration (a type's own "
               "lemmas) is proved where it is needed: it is counted, and is a member of no namespace here, at home or away. Also counted "
               "and not listed: what is named under something no directory is named for, and a declaration named above that depth. A "
               "namespace that another place's module adds to is not listed while any of it is at home. `root` is the first part of a "
               "name that is no part of its place",
}
EVERY_MEANS = (". This is every case in the population and layers shown, by enumeration: `considered` is how many were looked at, and "
               "the counts beside it are the ones left out, each with its reason. It is a list of where to look, not of what to do: "
               "a row says nothing about whether the mathematics is the same, redundant or missing. A declaration's reference to "
               "itself is not a user of it. Declarations that refer to each other rest on the same declarations, themselves included. "
               "`direct_only` leaves out what only a generated part of a declaration refers to. Where a module is not known nothing is "
               "said of it, and the answer is not complete")


def every_single_use(g, a, pop, adj, users):
    by, rows = collections.Counter(), []
    for i in pop:
        us = [u for u in users[i] if u != i]
        by[len(us)] += 1
        if len(us) == 1:
            mine, its = g.rows[i]["module"], g.rows[us[0]]["module"]
            rows.append({**g.said(i), "user": g.names[us[0]],
                         "user_in_the_same_module": None if mine is None or its is None else mine == its})    # two unknowns are not one module
    rows.sort(key=lambda r: r["name"])
    cut = (0, 1, 2, 3, 5, 10, 20, 50, 100)
    strata = {(str(lo) if hi == lo + 1 else f"{lo}-{hi - 1}" if hi else f"{lo}+"): sum(k for d, k in by.items() if d >= lo and (not hi or d < hi))
              for lo, hi in zip(cut, cut[1:] + (0,))}
    return {"considered": len(pop), "by_users": {k: v for k, v in strata.items() if v},
            "in_the_same_module_as_the_user": sum(1 for r in rows if r["user_in_the_same_module"]),
            "module_not_known": sum(1 for r in rows if r["user_in_the_same_module"] is None)}, rows


def every_alike(g, a, pop, adj, users):
    bits, pos, at = ancestry(adj)
    by = collections.defaultdict(list)
    for i in pop:
        by[bits[i]].append(i)
    par = [[j for j in adj[i] if j != i] for i in range(len(adj))]
    rows, mutual, whole, divided, undefined, still = [], 0, 0, 0, 0, 0
    for b, ms in by.items():
        if not b or len(ms) < 2:
            continue
        each = all(b >> pos[m] & 1 for m in ms)             # they rest on themselves: they refer to each other
        mutual += each
        exact = collections.Counter()                       # the same declarations, and by as many routes to each?
        for m in ms:
            e, unknown = route_counts(par, m)
            exact[None if unknown else frozenset(e.items())] += 1
        counts = None if None in exact else sorted(exact.values(), reverse=True)
        undefined, whole, divided = undefined + (counts is None), whole + (counts is not None and len(counts) == 1), divided + bool(counts and len(counts) > 1)
        still += sum(k for k in counts or () if k > 1)
        where = [g.rows[m]["module"] for m in ms]
        rows.append({"rests_on": b.bit_count(), "members": sorted(g.names[m] for m in ms), "kinds": sorted({g.rows[m]["kind"] for m in ms}),
                     "modules": len({w for w in where if w is not None}), **({"module_not_known": where.count(None)} if None in where else {}),
                     "by_routes": counts, **({"refer_to_each_other": True} if each else {})})
    rows.sort(key=lambda r: (-len(r["members"]), r["members"]))
    return {"considered": len(pop), "rest_on_nothing_here": len(by.get(0, ())), "alone_in_what_they_rest_on": sum(1 for b, ms in by.items() if b and len(ms) == 1),
            "declarations_listed": sum(len(r["members"]) for r in rows), "sets_that_refer_to_each_other": mutual,
            "sets_alike_in_every_count_of_routes": whole, "sets_the_counts_of_routes_divide": divided, "sets_whose_counts_are_not_defined": undefined,
            "declarations_still_alike_by_routes": still}, rows


def every_together(g, a, pop, adj, users):
    if a.at_least < 1:
        raise Refused("--at-least is 1 or more")
    n, inside, show = len(adj), set(pop), max(a.at_least, a.rows_from or 0)
    direct = [frozenset(u for u in users[i] if u != i) for i in range(n)]
    able = {i for i in pop if len(direct[i]) >= a.at_least}
    co = collections.Counter()
    for u in range(n):
        refs = sorted(j for j in adj[u] if j in able and j != u)
        for k, x in enumerate(refs):
            for y in refs[k + 1:]:
                co[x * n + y] += 1
    ub, upos, _ = ancestry(users)                            # everything that rests on each declaration
    whole = [ub[i] | 1 << upos[i] for i in range(n)]
    stands = {w: i for i, w in enumerate(whole)}
    rows, hist, nested, carried, pairs = [], {}, 0, 0, 0
    for key, c in co.items():
        if c < a.at_least:
            continue
        x, y = divmod(key, n)
        pairs += 1
        h = hist.setdefault(c, [0, 0, 0, 0])                 # pairs, one rests on the other, one stands for both, left
        h[0] += 1
        if ub[x] >> upos[y] & 1 or ub[y] >> upos[x] & 1:
            nested += 1
            h[1] += 1
            continue
        both = whole[x] & whole[y]
        if both in stands:
            carried += 1
            h[2] += 1
            continue
        h[3] += 1
        if c >= show:
            x, y = sorted((g.names[x], g.names[y]))          # by name: the order the graph happened to be read in is not in the list
            rows.append({"x": x, "y": y, "referred_to_together_by": c, "rest_on_both": both.bit_count(),
                         **({"never_apart": True} if direct[g.at[x]] == direct[g.at[y]] else {})})
    rows.sort(key=lambda r: (-r["referred_to_together_by"], r["x"], r["y"]))
    of_all = len(pop) * (len(pop) - 1) // 2
    return {"considered": len(pop), "at_least": a.at_least, "rows_from": show, "declarations_with_that_many_users": len(able),
            "pairs_of_those_considered": of_all, "referred_to_together_by_fewer": of_all - pairs,
            "pairs_referred_to_together": pairs, "one_rests_on_the_other": nested, "one_declaration_stands_for_the_pair": carried,
            "left": pairs - nested - carried, "never_apart": sum(1 for r in rows if r.get("never_apart")),
            "by_how_many_refer_to_both": {"columns": ["pairs", "one_rests_on_the_other", "one_declaration_stands_for_the_pair", "left"],
                                          **{str(c): hist[c] for c in sorted(hist)}}}, rows


def written_name(name):
    """A private declaration's name as it was written: Lean keeps it as `_private.Module.0.Name`."""
    if name.startswith("_private."):
        _, found, tail = name.partition(".0.")
        if found:
            return tail
    return name


def every_address(g, a, pop, adj, users):
    if a.depth < 1:
        raise Refused("--depth is 1 or more")
    d, inside, n = a.depth, set(pop), len(adj)
    written = [written_name(g.names[i]).split(".") for i in range(n)]
    declared = {".".join(w) for w in written}
    heads = collections.Counter(w[0] for w in written)
    root = a.root or max(heads, key=lambda h: (heads[h], h))          # the most common first part; of two as common, the later by name
    if root not in heads:
        raise Refused(f"no declaration's name begins with {root}")

    def place(module):                           # a package that is no namespace (CascadeMemory) is not part of the place
        parts = module.split(".")
        return tuple(parts if parts[0] in heads and parts[0] != root else parts[1:])
    homes = [place(g.rows[i]["module"]) if g.rows[i]["module"] else () for i in range(n)]
    places = {h[:d] for h in homes if len(h) >= d}
    under, short, bare, flat, nowhere, typed = {}, 0, 0, 0, 0, 0
    for i in range(n):
        off = written[i][0] == root
        space = tuple(written[i][off:-1])
        if not homes[i] or len(space) < d:
            short += i in inside and bool(homes[i])
            bare += i in inside and not g.rows[i]["module"]
            flat += i in inside and bool(g.rows[i]["module"]) and not homes[i]
            continue
        if space[:d] not in places:
            nowhere += i in inside
            continue
        if any(".".join(written[i][:off + k]) in declared for k in range(1, len(space) + 1)):
            typed += i in inside                 # named under a declaration: proved where it is needed, and a member of no namespace here
            continue
        for k in range(d, len(space) + 1):
            at = under.setdefault((off, space[:k]), [0, []])
            at[0] += homes[i][:d] == space[:d]
            at[1].append(i)
    rows = []
    for (off, space), (home, ms) in under.items():
        if home or len(space) > d and not under[off, space[:-1]][0] or not inside.intersection(ms):
            continue                             # some of it is at home; or the namespace above it is away already
        modules = sorted({g.rows[i]["module"] for i in ms})
        rows.append({"namespace": ".".join(([root] if off else []) + list(space)), "declarations": len(ms),
                     "of_those_considered": len(inside.intersection(ms)), "in_modules": modules[:a.show], "modules": len(modules),
                     "members": sorted(g.names[i] for i in ms)})
    rows.sort(key=lambda r: r["namespace"])
    return {"considered": len(pop), "depth": d, "root": root, "named_above_that_depth": short, "without_a_module": bare,
            "in_a_module_that_is_no_place": flat, "under_a_name_no_directory_has": nowhere, "under_a_declaration's_name": typed,
            "namespaces_compared": len(under), "declarations_listed": sum(r["declarations"] for r in rows),
            "of_those_considered_listed": sum(r["of_those_considered"] for r in rows)}, rows


def cmd_every(g, a):
    """One family of observations over the whole population, exhausted."""
    adj, users = g.view(a.layers, a.direct_only), g.view(a.layers, a.direct_only, reverse=True)
    keep = matcher(a.inside) if a.inside else None
    pop = [i for i in range(len(adj)) if keep is None or keep(g, i)]
    if not pop:
        raise Refused("no declaration is under " + ", ".join(a.inside) if a.inside else "there is no declaration here")
    ok, why = standing(g)
    head, rows = {"single-use": every_single_use, "alike": every_alike, "together": every_together, "address": every_address}[a.family](g, a, pop, adj, users)
    return {"family": a.family, "complete": ok, "why_not": why, "population": len(adj), **({"inside": a.inside} if a.inside else {}),
            "layers": list(a.layers), "direct_only": bool(a.direct_only), **head, "means": EVERY[a.family] + EVERY_MEANS, **page(rows, a)}


# ---- the prime reading: each declaration a prime, each row the exact number of routes to everything it rests on

PRIMES = "p1"                                   # the rule a prime is given by: another rule has another name
WITNESSES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)


def is_prime(n):
    """Miller-Rabin on the first twelve primes, which is exact below 318665857834031151167461 (the least composite all
    twelve pass); nothing is said of a number from there on."""
    if n >= 318665857834031151167461:
        raise ValueError("beyond where twelve witnesses decide")
    if n < 2:
        return False
    for p in WITNESSES:
        if n % p == 0:
            return n == p
    d, r = n - 1, 0
    while d % 2 == 0:
        d, r = d // 2, r + 1
    for a in WITNESSES:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(r - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def prime_of(name):
    """A unit's prime: the least prime from where the SHA-256 of its name falls between 2^60 and 2^61.  It is the name's
    alone, the same in every edition and whatever else is declared.  A renamed declaration is another unit."""
    h = int.from_bytes(hashlib.sha256(f"cascade-prime-{PRIMES}\n{name}".encode("utf-8")).digest()[:8], "big") >> 4 | 1 << 60 | 1
    while not is_prime(h):
        h += 2
    return h


def scores(par, known=None):
    """(score, depth, sets): S(x) is the sum over the distinct direct parents y of x of 1 + S(y), 0 where there is none, and
    the depth is the longest route down.  Neither is defined, None, for declarations that refer to each other or rest on
    some that do.  `sets` is every set of them, each after all it rests on.  `known`: {node: (score, depth)} taken as given."""
    import families
    n = len(par)
    sets = families.sccs(n, par)
    S, depth = [None] * n, [None] * n
    for c in sets:
        i = c[0]
        if known is not None and i in known:
            for j in c:
                S[j], depth[j] = known[j]
        elif len(c) == 1 and all(S[j] is not None for j in par[i]):
            S[i], depth[i] = sum(1 + S[j] for j in par[i]), 1 + max((depth[j] for j in par[i]), default=-1)
    return S, depth, sets


def as_one(par, sets):
    """The same references with each set of declarations that refer to each other as one unit: (the unit of each
    declaration, the units' parents, references inside a set, references that became one with another)."""
    of = [0] * len(par)
    for k, c in enumerate(sets):
        for i in c:
            of[i] = k
    units = [sorted({of[j] for i in c for j in par[i]} - {k}) for k, c in enumerate(sets)]
    inside = sum(1 for i in range(len(par)) for j in par[i] if of[j] == of[i])
    return of, units, inside, sum(map(len, par)) - inside - sum(map(len, units))


def cmd_score(g, a):
    """The prime reading of the references: the score of every declaration by the parent rule and again as the sum of its
    exact row, counted forwards from it."""
    adj = g.view(a.layers, a.direct_only)
    n = len(adj)
    par = [sorted(set(adj[i]) - {i}) for i in range(n)]
    ok, why = standing(g)
    S, depth, sets = scores(par)
    of, units, inside, merged = as_one(par, sets)
    T, tdepth, _ = scores(units)                              # with the sets as one unit nothing is left undefined
    primes = [prime_of(x) for x in g.names]
    if len(set(primes)) != n:
        raise Refused(f"two declarations have one prime under rule {PRIMES}: it does not serve this population")
    head = {"complete": ok, "why_not": why, "population": n, "layers": list(a.layers), "direct_only": bool(a.direct_only)}
    if a.name:
        if a.inside or a.against:
            raise Refused("one declaration's row is not a list: leave --in and --against out, or leave the name out")
        v = g.find(a.name)
        e, unknown = route_counts(par, v)
        if (S[v] is None) != bool(unknown) or (S[v] is not None and sum(e.values()) != S[v]):
            raise Refused(f"the two computations of the score differ for {g.names[v]}: nothing is answered")
        if v not in unknown:
            e[v] = 1                                          # the route of no step: the declaration's own prime, once
        rows = sorted(({"name": g.names[i], "prime": primes[i], "exponent": num(k)} for i, k in e.items()),
                      key=lambda r: (r["name"] != g.names[v], r["name"]))
        return {**head, "name": g.names[v], "prime": primes[v], "parents": len(par[v]),
                "score": NOT_DEFINED if S[v] is None else num(S[v]), "depth": depth[v],
                "sum_of_the_row_less_one": NOT_DEFINED if S[v] is None else num(sum(e.values()) - 1),
                "not_defined_coordinates": len(unknown), "own_coordinate": NOT_DEFINED if v in unknown else 1,
                "both_computations_agree": True, "compared_for": "this declaration alone",
                "score_with_sets_as_one": num(T[of[v]]), "means": SCORE_MEANS, **page(rows, a)}
    keep = matcher(a.inside) if a.inside else None
    pop = [i for i in range(n) if keep is None or keep(g, i)]
    if not pop:
        raise Refused("no declaration is under " + ", ".join(a.inside) if a.inside else "there is no declaration here")
    agree, apart, entries, squares, largest, rowsha = 0, [], 0, 0, 0, hashlib.sha256()
    for i in sorted(range(n), key=g.names.__getitem__):       # every declaration, counted forwards from itself
        e, unknown = route_counts(par, i)
        if S[i] is None:
            good = bool(unknown)
            rowsha.update(f"{g.names[i]}\t{NOT_DEFINED}\n".encode("utf-8"))
        else:
            good = not unknown and sum(e.values()) == S[i]
            entries, squares, largest = entries + len(e), squares + sum(k * k for k in e.values()), max(largest, max(e.values(), default=0))
            rowsha.update((f"{g.names[i]}\t{primes[i]}\t" + " ".join(f"{p}^{k}" for p, k in sorted((primes[j], k) for j, k in e.items()))
                           + "\n").encode("utf-8"))
        agree += good
        if not good:
            apart.append(g.names[i])
    for k in range(len(units)):                               # and every unit, with the sets as one
        e, unknown = route_counts(units, k)
        if unknown or sum(e.values()) != T[k]:
            apart.append("as one: " + min(g.names[i] for i in sets[k]))
    if apart:
        raise Refused(f"the two computations of the score differ for {len(apart)} declarations, {apart[0]} among them: nothing is answered")
    many = [sorted(g.names[i] for i in c) for c in sets if len(c) > 1]
    digest = lambda i: hashlib.sha256("\n".join(sorted(g.names[j] for j in par[i])).encode("utf-8")).hexdigest()[:16]
    rows = [{"name": g.names[i], "prime": primes[i], "score": None if S[i] is None else num(S[i]), "depth": depth[i], "parents": len(par[i]),
             "parents_digest": digest(i), "score_with_sets_as_one": num(T[of[i]]), "depth_with_sets_as_one": tdepth[of[i]]} for i in pop]
    rows.sort(key=lambda r: r["name"])
    known = [S[i] for i in pop if S[i] is not None]
    res = {**head, **({"inside": a.inside} if a.inside else {}), "considered": len(pop),
           "primes": {"rule": PRIMES, "units": n, "distinct": True, "least": min(primes), "greatest": max(primes),
                      "sha256": hashlib.sha256("".join(f"{x}\t{p}\n" for x, p in sorted(zip(g.names, primes))).encode("utf-8")).hexdigest()},
           "references": sum(map(len, par)), "references_to_itself": sum(1 for i in range(n) if i in adj[i]),
           "sets_that_refer_to_each_other": len(many), "declarations_in_them": sum(map(len, many)), "sets": many[:a.show],
           "as_one": {"units": len(units), "units_considered": len({of[i] for i in pop}),
                      "references_inside_a_set": inside, "references_that_became_one": merged,
                      "sum_of_scores_over_declarations": num(sum(T[of[i]] for i in pop)),
                      "sum_of_scores_over_units": num(sum(T[k] for k in {of[i] for i in pop})),
                      "largest_score": num(max(T[of[i]] for i in pop)), "deepest": max(tdepth[of[i]] for i in pop)},
           "both_computations_agree": agree, "of": n, "rows_sha256": rowsha.hexdigest(),
           "row_entries": entries, "sum_of_squared_exponents": num(squares), "largest_exponent": num(largest),
           "defined": len(known), "not_defined": len(pop) - len(known), "roots": sum(1 for s in known if s == 0),
           "sum_of_scores": num(sum(known)), "sum_of_squared_scores": num(sum(s * s for s in known)), "largest_score": num(max(known)) if known else None,
           "deepest": max((depth[i] for i in pop if depth[i] is not None), default=None),
           "by_score": strata(s for s in known if s), "by_depth": dict(sorted(collections.Counter(depth[i] for i in pop if depth[i] is not None).items()))}
    res["of_population"] = res.pop("of")                      # `of` is the edition's identity in every answer
    if a.against:
        if a.inside:
            raise Refused("--against compares the whole population: leave --in out")
        if not ok:
            raise Refused("--against needs every reference read exactly, and here " + "; ".join(why)
                          + ": a difference could be what was not read, not a change")
        res["against"] = against(g, a, par, S, depth, rows)
    if a.out:                                                 # the list's first line says what it is a list of
        text = "".join(json.dumps(r, ensure_ascii=False, sort_keys=True) + "\n" for r in rows)
        bound = {"list": SCORE_LIST, "of": identity(g), "layers": list(a.layers), "direct_only": bool(a.direct_only), "complete": ok,
                 "inside": a.inside or None, "population": n, "count": len(rows), "rows_sha256": hashlib.sha256(text.encode("utf-8")).hexdigest()}
        bound["sha256"] = binding(bound, text)
        path = pathlib.Path(a.out)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(bound, ensure_ascii=False, sort_keys=True) + "\n" + text, encoding="utf-8")
        return {**res, "means": SCORE_MEANS, "count": len(rows), "written": a.out, "sha256": bound["sha256"],
                "list_rows_sha256": bound["rows_sha256"], "list": SCORE_LIST}
    return {**res, "means": SCORE_MEANS, **page(rows, a)}


SCORE_LIST = "score-list-2"
SCORE_HEAD = {"list": str, "of": dict, "layers": list, "direct_only": bool, "complete": bool, "inside": (list, type(None)),
              "population": int, "count": int, "rows_sha256": str, "sha256": str}
SCORE_ROW = {"name": str, "score": (int, str, type(None)), "depth": (int, type(None)), "parents": int, "parents_digest": str}


def binding(head, text):
    """One digest of what a list says it is and of its rows together: the first line without this digest, then the rows."""
    said = {k: v for k, v in head.items() if k != "sha256"}
    return hashlib.sha256((json.dumps(said, ensure_ascii=False, sort_keys=True) + "\n" + text).encode("utf-8")).hexdigest()


def typed(doc, kinds):
    """The first key a record lacks or holds as another kind of value (a truth value is not a number); None when it has all."""
    for key, kind in kinds.items():
        if key not in doc or not isinstance(doc[key], kind) or (isinstance(doc[key], bool) and kind is not bool):
            return key
    return None


def read_score_list(a):
    """The rows of a list `score --out` wrote, after its first line has been held against this call and its rows
    against that line: {name: row}, and the first line."""
    no = lambda why: Refused(f"{a.against} is not a list this comparison can read: {why}")
    try:
        lines = pathlib.Path(a.against).read_text(encoding="utf-8").splitlines(keepends=True)
        head = json.loads(lines[0]) if lines else None
    except (OSError, ValueError) as e:
        raise no(e)
    if not isinstance(head, dict) or head.get("list") != SCORE_LIST:
        raise no(f"its first line does not say it is a {SCORE_LIST}")
    lacks = typed(head, SCORE_HEAD)
    if lacks or not isinstance(head["of"].get("digest"), str):
        raise no(f"its first line does not say `{lacks or 'of'}` as such a list does")
    text = "".join(lines[1:])
    if head["inside"] is not None:
        raise no("it lists a selection (" + ", ".join(map(str, head["inside"])) + "), not a whole population")
    if (head["layers"], head["direct_only"]) != (list(a.layers), bool(a.direct_only)):
        raise no(f"it reads the layers {head['layers']}, direct only {head['direct_only']}; this call reads {list(a.layers)}, {bool(a.direct_only)}")
    if hashlib.sha256(text.encode("utf-8")).hexdigest() != head["rows_sha256"] or head["count"] != len(lines) - 1 \
            or head["population"] != head["count"]:
        raise no("its rows are not the ones its first line counts and digests")
    if binding(head, text) != head["sha256"]:
        raise no("its first line is not the one these rows were written under")
    if not head["complete"]:
        raise no("it was written from references that were not all read exactly: a difference from it could be what was not read, not a change")
    old = {}
    for k, line in enumerate(lines[1:], 2):
        try:
            r = json.loads(line)
        except ValueError as e:
            raise no(f"line {k}: {e}")
        if not isinstance(r, dict) or typed(r, SCORE_ROW):
            raise no(f"line {k} is not a row of scores")
        if (r["score"] is None) != (r["depth"] is None) or (isinstance(r["score"], str) and not r["score"].isdigit()) or r["name"] in old:
            raise no(f"line {k} is not a row of scores")
        old[r["name"]] = r
    return old, head


def against(g, a, par, S, depth, rows):
    """What changed since an earlier list, what the change called into doubt, and whether repairing only that gives the
    scores a computation from nothing gives."""
    new = {r["name"]: r for r in rows}
    old, then = read_score_list(a)
    seeds = [g.at[x] for x, r in new.items() if x not in old or (old[x]["parents"], old[x]["parents_digest"]) != (r["parents"], r["parents_digest"])]
    users = [[] for _ in par]
    for i, ps in enumerate(par):
        for j in ps:
            users[j].append(i)
    doubt = set(reach(users, seeds))
    kept = {i: (old[g.names[i]]["score"], old[g.names[i]]["depth"]) for i in range(len(par)) if i not in doubt}
    kept = {i: (int(s) if isinstance(s, str) else s, d) for i, (s, d) in kept.items()}
    R, rdepth, _ = scores(par, kept)                          # the old scores stand outside the doubt; inside it they are computed
    changed = [x for x, r in new.items() if x in old and (old[x]["score"], old[x]["depth"]) != (r["score"], r["depth"])]
    return {"then": {"of": then["of"], "complete": then["complete"], "rows_sha256": then["rows_sha256"], "sha256": then["sha256"]},
            "compared": "the score and the depth of each declaration; the rows are not compared",
            "declarations_then": len(old), "added": len(new.keys() - old.keys()), "gone": len(old.keys() - new.keys()),
            "direct_parents_changed": sum(1 for i in seeds if g.names[i] in old), "in_doubt": len(doubt),
            "score_or_depth_changed": len(changed), "changed_outside_the_doubt": sum(1 for x in changed if g.at[x] not in doubt),
            "repair_gives_what_a_clean_computation_gives": (R, rdepth) == (S, depth),
            "changed": sorted(changed)[:a.show]}


SCORE_MEANS = ("Each declaration is one unit with a prime of its own (rule p1: the least prime from where the SHA-256 of its name falls "
               "between 2^60 and 2^61, so a name has the same prime in every edition). Its row is, for itself and each declaration it rests "
               "on, the exact number of routes to it through distinct direct references in the layers shown: the exponent of that "
               "declaration's prime in the product of its own prime and its parents' products. The score is the sum of the row less one. "
               "It is computed twice, by the rule score = sum over parents of (1 + the parent's score) and by counting the routes forwards "
               "from each declaration, and `both_computations_agree` of `of_population` says for how many the two are equal; were they "
               "not all, nothing would be answered. A declaration that has no parent has score and depth 0. A reference to itself is no "
               "parent and is counted. Declarations that refer to each other, and whatever rests on them, have no finite row: their score "
               "is `null`, `not defined`, never 0, and where no score is defined the largest is `null` too. `score_with_sets_as_one` "
               "counts each such set as one unit, which loses the references inside it and makes one of those that lead from it to the "
               "same unit; `as_one` adds those scores once for each declaration (`sum_of_scores_over_declarations`: a set of three "
               "counts three times) and once for each unit (`sum_of_scores_over_units`). For one declaration the two computations are "
               "compared for that declaration alone. A list written with --out begins with a line saying what it lists: the edition, "
               "the layers, whether it is a selection, whether every reference was read exactly, how many rows, their digest, and "
               "one digest of that line and the rows together. --against reads only a whole list of the same layers, written and "
               "read with every reference read exactly, whose line and rows are the ones that digest binds, and compares scores and "
               "depths, not rows; a list or a reading with something left out is refused, since a difference could then be what "
               "was not read. A score is a count of routes: it says how much is inherited and how repeatedly, not what is important")


BAN = ('a ban is "Name", {"any": ["A", "B"]}, {"all": ["A", "B"]} or {"to": "Name", "routes": 2} with, if wanted, '
       '"first": "statement" for the layers of the first step')


def read_bans(g, a):
    """[(label, kind, nodes or (node, least, first layers))]: a single name, {"any": [...]} (all of them are removed),
    {"all": [...]} (using all of them together is barred) or {"to": name, "routes": k, "first": layers} (resting on it by at
    least k routes, the first step of each in those layers when they are named)."""
    spec = [json.loads(b) if b.lstrip().startswith("{") else b for b in a.ban or []]
    if a.bans:
        got = json.loads(pathlib.Path(a.bans).read_text(encoding="utf-8"))
        if not isinstance(got, list):
            raise Refused("bans are a list: " + BAN)
        spec += got
    bans = []
    for b in spec:
        if isinstance(b, str):
            bans.append((b, "any", [g.find(b)]))
        elif isinstance(b, dict) and len(b) == 1 and next(iter(b)) in ("any", "all") and isinstance(next(iter(b.values())), list) and next(iter(b.values())):
            kind, names = next(iter(b.items()))
            bans.append((f"{kind}: " + ", ".join(names), kind, [g.find(n) for n in names]))
        elif isinstance(b, dict) and isinstance(b.get("to"), str) and type(b.get("routes")) is int and b["routes"] >= 1 and set(b) <= {"to", "routes", "first"}:
            try:                                 # a number of routes is a whole number, 1 or more: true is not one
                first = layers(b["first"] if isinstance(b["first"], str) else ",".join(b["first"])) if "first" in b else None
            except (argparse.ArgumentTypeError, TypeError):
                raise Refused("first: layers are statement, body and proof") from None
            if first is not None and not first:
                raise Refused("first: name the layers of the first step, statement, body or proof, or leave `first` out")
            bans.append((f"{b['routes']} route{'s' if b['routes'] > 1 else ''} to {b['to']}" + (f", the first step in {','.join(first)}" if first else ""),
                         "routes", (g.find(b["to"]), b["routes"], first)))
        else:
            raise Refused(BAN)
    return bans


def cmd_respond(g, a):
    """Which declarations each ban bars, the classes of declarations that answer alike, and what would split a class."""
    adj = g.view(a.layers, a.direct_only)
    bits, pos, at = ancestry(adj)
    ok, why = standing(g)
    keep = matcher(a.inside) if a.inside else None
    pop = [i for i in range(len(bits)) if keep is None or keep(g, i)]
    if not pop:
        raise Refused("no declaration is under " + ", ".join(a.inside))
    bans = read_bans(g, a)
    if a.draw:
        users = g.view(a.layers, a.direct_only, reverse=True)
        used = [i for i in range(len(bits)) if users[i]]
        rng = random.Random(a.seed)
        bans += [(g.names[i], "any", [i]) for i in rng.sample(used, min(a.draw, len(used)))]
    if not bans and not a.class_of:
        raise Refused("respond takes --ban NAME, --bans FILE or --draw N, or --class-of NAME to ask what would split a class with no ban yet")
    masks, users, firsts = [], None, {}
    for _, kind, what in bans:
        if kind != "routes":
            masks.append((kind, sum(1 << pos[x] for x in set(what))))
            continue
        t, least, first = what
        users = users or g.view(a.layers, a.direct_only, reverse=True)
        ways, unknown = routes_into(adj, users, t)
        if first:                                # the first step in those layers, then any route from where it lands
            step = firsts.setdefault(tuple(first), g.view(first, a.direct_only))
            ways, unknown, plain, vague = {t: 1}, set(), ways, unknown
            for i in pop:
                hits = [j for j in step[i] if j in plain or j in vague]
                if i == t or not hits:
                    continue
                if least > 1 and any(j in vague for j in hits):
                    unknown.add(i)
                else:
                    ways[i] = sum(plain.get(j, 1) for j in hits)
        elif least == 1:                         # resting on it at all is known where the number of routes is not
            ways, unknown = {**ways, **dict.fromkeys(unknown, 1)}, set()
        masks.append((kind, (ways, unknown, least)))
    sig = {}
    barred, vague_for = [0] * len(bans), [0] * len(bans)
    for i in pop:
        own = bits[i] | 1 << pos[i]
        s = u = 0
        for k, (kind, m) in enumerate(masks):
            if kind == "routes":
                if i in m[1]:
                    u |= 1 << k
                    vague_for[k] += 1
                    continue
                hit = m[0].get(i, 0) >= m[2]
            else:
                hit = (own & m == m) if kind == "all" else own & m
            if hit:
                s |= 1 << k
                barred[k] += 1
        sig.setdefault((s, u), []).append(i)
    import math
    n = len(pop)
    sizes = sorted((len(c) for c in sig.values()), reverse=True)
    res = {"complete": ok, "why_not": why, "population": n, "bans": [{"ban": label, "bars": barred[k], **({"not_known": vague_for[k]} if vague_for[k] else {})}
                                                                            for k, (label, _, _) in enumerate(bans)][:a.show],
           "bans_count": len(bans), **({"drawn": a.draw, "seed": a.seed} if a.draw else {}),
           "classes": len(sig), "alone_in_their_class": sum(1 for x in sizes if x == 1), "largest_classes": sizes[:8],
           "bits_told": round(math.log2(n) - sum(x * math.log2(x) for x in sizes) / n, 4), "bits_to_tell_all_apart": round(math.log2(n), 4)}
    means = ("a declaration is barred by a ban when it is one of the banned or rests on them: on any of them for a name or `any`, on all of "
             "them for `all`; by `{to, routes}` when at least that many chains of references lead from it to the one named, the first "
             "step of each in the layers of `first` where that is given (--layers still chooses the later steps). `not_known`: a chain "
             "there passes declarations that refer to each other, so the number is not defined; that is an answer of its own and "
             "is never read as not barred. Declarations in one class answer every ban alike. This is exact for the bans given; drawn bans are a sample "
             "of bans, and classes they leave together may still differ")
    if a.class_of:
        v = g.find(a.class_of)
        if keep is not None and not keep(g, v):
            raise Refused(f"{g.names[v]} is not in the population asked for")
        cls = next(c for c in sig.values() if v in c)
        seen = collections.Counter()
        for i in cls:
            for x in members(bits[i] | 1 << pos[i], at):
                seen[x] += 1
        m = len(cls)
        gain = lambda k: (m * math.log2(m) - k * math.log2(k) - (m - k) * math.log2(m - k)) / m
        cand = sorted(((round(gain(k), 4), g.names[x], k) for x, k in seen.items() if 0 < k < m), key=lambda t: (-t[0], t[1]))
        supports = len({bits[i] for i in cls})
        res["class_of"] = {"name": g.names[v], "size": m, "members": sorted(g.names[i] for i in cls)[:a.show],
                           "single_bans_that_split_it": len(cand),
                           "best": [{"ban": name, "bars": k, "leaves": m - k, "bits": b} for b, name, k in cand[:a.candidates]],
                           "different_supports_in_it": supports,
                           **({"no_ban_splits": "its members rest on the same declarations in these layers or differ only in themselves: "
                                                "no ban here separates more than a member from the rest; other layers or route counts may"}
                              if supports == 1 and m > 1 else {})}
        means += (". `best` lists single bans by how evenly they split the class (`bits`); a rare split is at the end of the whole list, "
                  "which --candidates lengthens")
    rows = sorted(({"size": len(c), "barred_by": [bans[k][0] for k in range(len(bans)) if s >> k & 1][:a.show], "barred_by_count": bin(s).count("1"),
                    **({"not_known_for": [bans[k][0] for k in range(len(bans)) if u >> k & 1][:a.show]} if u else {}),
                    "first": sorted(g.names[i] for i in c)[:3]} for (s, u), c in sig.items()), key=lambda r: (-r["size"], r["first"]))
    res.update(means=means, **page(rows, a))
    return res


def read_labels(g, a):
    sets, about = labels_of(g, json.loads(pathlib.Path(a.labels).read_text(encoding="utf-8")))
    return sets, about


def letters_of(words, sets):
    letters = [x for w in words for x in w.split()]
    unknown = [x for x in letters if x not in sets]
    if unknown or len(letters) < 2:
        raise Refused(f"a word has two or more labels of the file; not labels: {unknown}")
    return letters


def ask_word(g, adj, letters, sets, reverse=False, witnesses=True):
    order = order_of(adj)
    res = {}
    for mode in ("contiguous", "stuttering", "gapped"):
        path = word_route(adj, letters, sets, mode)
        n = word_count(adj, order, letters, sets, mode)
        if n is not None and bool(n) != (path is not None):
            raise SystemExit("the search and the count disagree: a defect of this program")
        most, along = most_repeats(adj, order, letters, sets, mode)
        res[mode] = {"realized": path is not None, "count": None if n is None else str(n), "most_rounds": most}
        if witnesses:
            res[mode]["shortest"] = route(g, path, reverse)
            if most and most > 1:
                res[mode]["rounds_route"] = route(g, along, reverse)
    pairs = []
    for x, y in zip(letters, letters[1:]):
        e = next(((i, j) for i in sorted(sets[x]) for j in adj[i] if j in sets[y]), None)
        pairs.append(None if e is None else [g.names[e[0]], g.names[e[1]]])
    res["projected"] = {"realized": all(pairs), **({"edges": pairs} if witnesses else {})}
    return res


def cmd_word(g, a):
    sets, about = read_labels(g, a)
    letters = letters_of(a.word, sets)
    ok, why = standing(g)
    res = {"word": letters, "labels": about, "complete": ok, "why_not": why, "by_layers": {}}
    several = collections.Counter(i for k in set(letters) for i in sets[k])
    alone = {k: {i for i in v if several[i] < 2} for k, v in sets.items()}
    choices = [a.layers] if len(a.layers) == 1 else [a.layers, *([x] for x in a.layers)]
    for ls in choices:
        adj, dropped = acyclic(g.view(ls, a.direct_only, a.reverse))
        got = ask_word(g, adj, letters, sets, a.reverse, witnesses=ls is a.layers)
        if any(c > 1 for c in several.values()):
            got["without_declarations_bearing_two_of_these_labels"] = {
                m: r["realized"] for m, r in ask_word(g, adj, letters, alone, a.reverse, False).items()}
        if dropped:
            got["edges_inside_cycles_left_out"] = len(dropped)
        res["by_layers"]["+".join(ls)] = got
    first = res["by_layers"]["+".join(a.layers)]
    if first["projected"]["realized"] and not first["gapped"]["realized"]:
        res["note"] = "the labels' own diagram shows this word and no route of declarations realizes it"
    return res


def cmd_returns(g, a):
    sets, about = read_labels(g, a)
    adj, dropped = acyclic(g.view(a.layers, a.direct_only, a.reverse))
    order = order_of(adj)
    ok, why = standing(g)
    res = {"labels": about, "complete": ok, "why_not": why, "returns": {}}
    if dropped:
        res["edges_inside_cycles_left_out"] = len(dropped)
    for k in a.label or sorted(sets):
        if k not in sets:
            raise Refused(f"no label {k} in the file")
        r = returns(adj, order, sets[k])
        res["returns"][k] = {**{x: r[x] for x in ("first_returns", "returned_to", "most")},
                             **{x: route(g, r[x], a.reverse) for x in ("shortest", "longest", "most_route")}}
    return res


def statistic(adj, order, sets, a, letters):
    if letters:
        return {m: word_count(adj, order, letters, sets, m) for m in ("contiguous", "gapped")} | \
               {"rounds_" + m: most_repeats(adj, order, letters, sets, m)[0] for m in ("contiguous", "gapped")}
    r = returns(adj, order, sets[a.returning])
    return {"first_returns": r["first_returns"], "most": r["most"]}


def cmd_controls(g, a):
    sets, about = read_labels(g, a)
    letters = letters_of([a.word], sets) if a.word else None
    if not letters and a.returning not in sets:
        raise Refused("give --word or --return with labels of the file")
    adj, dropped = acyclic(g.view(a.layers, a.direct_only, a.reverse))
    order = order_of(adj)
    seen = statistic(adj, order, sets, a, letters)
    draws, t0 = [], time.time()
    for k in range(a.draws):
        if time.time() - t0 > a.seconds:
            break
        draws.append(statistic(adj, order, dealt(g, adj, sets, a.shuffle, random.Random(f"{a.seed}:{k}")), a, letters))
    out = {}
    for x, v in seen.items():
        vals = sorted(d[x] for d in draws)
        ge, le = sum(1 for w in vals if w >= v), sum(1 for w in vals if w <= v)
        out[x] = {"observed": str(v), "dealt": {"least": str(vals[0]), "median": str(vals[len(vals) // 2]), "most": str(vals[-1])} if vals else None,
                  "dealt_with_as_many_or_more": ge, "dealt_with_as_many_or_fewer": le,
                  "fraction_as_many_or_more": round((ge + 1) / (len(vals) + 1), 4) if vals else None,
                  "fraction_as_many_or_fewer": round((le + 1) / (len(vals) + 1), 4) if vals else None}
    ok, why = standing(g)
    return {"question": a.word or f"returns to {a.returning}", "labels": about, "shuffle": a.shuffle, "seed": a.seed,
            "draws": len(draws), "draws_asked": a.draws, "complete": ok and len(draws) == a.draws,
            "why_not": why + (["the time given ran out before all draws"] if len(draws) < a.draws else []), "statistics": out,
            "means": "how unusual the observation is among labels dealt this way, and nothing more. Labels that follow modules cluster, "
                     "so `declaration` and `level` make almost any such labelling look unusual; `module` is the fair comparison for them"}


COMMANDS = {"coverage": cmd_coverage, "uses": cmd_trace, "used-by": cmd_trace, "export": cmd_export, "path": cmd_path, "cut": cmd_cut,
            "joint": cmd_joint, "gates": cmd_gates, "corner": cmd_corner, "exchange": cmd_exchange, "counts": cmd_counts, "respond": cmd_respond,
            "every": cmd_every, "score": cmd_score,
            "word": cmd_word, "returns": cmd_returns, "controls": cmd_controls}


def layers(text):
    got = [x for x in LAYERS if x in text.split(",")]
    if len(got) != len(set(text.split(","))):
        raise argparse.ArgumentTypeError("layers are statement, body and proof")
    return got


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--from", dest="where")
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in COMMANDS:
        p = sub.add_parser(name)
        p.add_argument("--layers", type=layers, default=list(LAYERS))
        p.add_argument("--direct-only", action="store_true")
        if name in ("path", "cut", "word", "returns", "controls"):
            p.add_argument("--reverse", action="store_true")
        p.add_argument("--offset", type=int, default=0)
        p.add_argument("--limit", type=int, default=100)
        p.add_argument("--out")
        if name in ("uses", "used-by"):
            p.add_argument("name")
            p.add_argument("--transitive", action="store_true")
            p.add_argument("--in", dest="inside", nargs="+")
        if name in ("path", "cut"):
            p.add_argument("a")
            p.add_argument("b")
            p.add_argument("--all-in", nargs="+") if name == "path" else p.add_argument("--keep", nargs="+")
        if name == "joint":
            p.add_argument("names", nargs="+")
            p.add_argument("--minimal", type=int, default=12, help="how many minimal members to describe, those that carry most first")
        if name == "gates":
            p.add_argument("name")
            p.add_argument("--of", help="one user: the declarations every one of its routes passes")
            p.add_argument("--min", type=int, default=1, help="list the gates that carry at least this many")
            p.add_argument("--max", type=int, help="and at most this many")
        if name in ("corner", "exchange"):
            p.add_argument("a")
            p.add_argument("b")
            p.add_argument("--show", type=int, default=12, help="how many names to give in each short list")
        if name == "corner":
            p.add_argument("c")
            p.add_argument("--check", metavar="D", help="a declaration to compare with the corner")
            p.add_argument("--clamp", action="store_true", help="where the arithmetic leaves 2 or -1, read them as 1 and 0")
            p.add_argument("--near", type=int, default=8, help="how many nearest declarations to give")
        if name == "exchange":
            p.add_argument("--vacant", action="store_true", help="list the places without a fourth corner")
        if name == "counts":
            p.add_argument("name")
            p.add_argument("--with", dest="other", metavar="OTHER", help="a second declaration to compare coordinate by coordinate")
            p.add_argument("--inclusive", action="store_true", help="add the route of no step from the declaration to itself, beside any that come back to it")
            p.add_argument("--first", type=layers, metavar="LAYERS", help="only chains whose first step is in these layers; later steps as --layers")
            p.add_argument("--min", type=int, default=1, help="list the declarations reached by at least this many chains")
            p.add_argument("--show", type=int, default=12)
        if name == "respond":
            p.add_argument("--ban", action="append", metavar="NAME", help="one declaration removed, or one ban as JSON; may be repeated")
            p.add_argument("--bans", metavar="FILE", help='a JSON list of "Name", {"any": [...]}, {"all": [...]} and {"to": "Name", "routes": 2, "first": "statement"}')
            p.add_argument("--draw", type=int, default=0, help="as many single bans drawn from the declarations something uses")
            p.add_argument("--seed", type=int, default=0)
            p.add_argument("--in", dest="inside", nargs="+", help="the population whose answers are compared")
            p.add_argument("--class-of", metavar="NAME", help="what would split the class this declaration is in")
            p.add_argument("--candidates", type=int, default=10)
            p.add_argument("--show", type=int, default=12)
        if name == "every":
            p.add_argument("family", choices=sorted(EVERY))
            p.add_argument("--in", dest="inside", nargs="+", help="the declarations looked at; what refers to them is still the whole population")
            p.add_argument("--at-least", type=int, default=2, help="together: how many declarations refer to both directly")
            p.add_argument("--depth", type=int, default=1, help="address: how many parts of the path and the name are compared")
            p.add_argument("--root", help="address: the first part of a name that is no part of its place (default: the most common)")
            p.add_argument("--rows-from", type=int, help="together: list the pairs that at least this many refer to (default: --at-least); "
                                                         "the counts are of all from --at-least")
            p.add_argument("--show", type=int, default=12)
        if name == "score":
            p.add_argument("name", nargs="?", help="one declaration: its own row, prime by prime")
            p.add_argument("--in", dest="inside", nargs="+", help="the declarations listed; the references are still the whole population's")
            p.add_argument("--against", metavar="FILE", help="a list an earlier `score --out FILE` wrote: what changed, and what that put in doubt")
            p.add_argument("--show", type=int, default=12)
        if name in ("word", "returns", "controls"):
            p.add_argument("--labels", required=True)
        if name == "word":
            p.add_argument("word", nargs="+")
        if name == "returns":
            p.add_argument("--label", nargs="+")
        if name == "controls":
            p.add_argument("--word")
            p.add_argument("--return", dest="returning")
            p.add_argument("--shuffle", choices=("module", "level", "declaration"), default="module")
            p.add_argument("--draws", type=int, default=200)
            p.add_argument("--seed", type=int, default=1)
            p.add_argument("--seconds", type=int, default=1200)
    a = ap.parse_args(argv)
    g = load(a.where)
    res = {"schema": SCHEMA, "of": identity(g), **COMMANDS[a.cmd](g, a)}
    if a.cmd in ("word", "returns", "controls", "coverage", "cut") and a.out:
        tree.write_json(pathlib.Path(a.out), res)
        res = {"schema": SCHEMA, "of": res["of"], "written": a.out}
    print(json.dumps(res, indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
