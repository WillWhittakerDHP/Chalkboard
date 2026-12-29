#!/usr/bin/env python3
"""Who names whom among the compiled constants, before anything is folded together.

    incidence.py build --out DIR [--dump DIR] [--kept DIR]   one file for each unit, manifest.json, files.json
    incidence.py check DIR                                   every file is the one files.json describes, every target is there
    incidence.py about [--dir DIR]                           what it covers and counts
    incidence.py show NAME [--dir DIR] [--limit N]           one constant, written or generated: what it names in each role,
                                                             the constants outside the population among them by name, what
                                                             names it, and the written declaration it belongs to

The dump (finder.py, Dump.lean) has one row for every constant Lean compiled: the declarations somebody wrote and the
parts Lean generated for them (constructors, recursors, projections, equation lemmas, matchers, instances' fields).
This is that, as a relation: for every constant, the constants its type, its value and its constructors name, the
constants it names only as a literal, and the namespaces it names, each kept apart as a ROLE; the constant it was
generated for; and the constants outside the population (Mathlib, Lean) by name, which nothing else here keeps.

Nothing is decided here about which reference counts.  A reading that folds generated parts into the declaration they
belong to, drops a role, or follows only what somebody wrote is a PROJECTION of this, and says which: `project` is the one
dependencies.py and the edition's `graph/` give (written declarations; statement, definition and proof).

One file a unit.  A unit's file depends on that unit's rows and on which names the units it imports declare, and on
nothing else, which is what the dump's own key of the unit covers, with which of the imported units were read.  `--kept
DIR` keeps each file under that key, and a later build reads only the units whose key is new; what it writes is what a
build from nothing writes, byte for byte.  A kept file says which key it was kept under and is not believed under
another.  The kept directory is trusted beyond that: whoever can write there can write a record.

A target is [unit, place]: the place of a unit in this file's `units`, and of the constant in that unit's `names`.  A name
that stands in two units is two constants, and a reference means the one Lean would resolve from the unit that makes
it (the first in the units it imports, as families.py reads it).  A string is a constant outside the population.

DIR defaults to the served edition's (`/lab/corpus/current/incidence`); an edition made before this has none."""
import argparse
import collections
import hashlib
import json
import os
import pathlib
import shutil
import sys
import types

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402

SCHEMA = "CASCADE-INCIDENCE-1"
EDITION = pathlib.Path("/lab/corpus/current/incidence")
ROLES = ("type", "value", "constructors", "type_literals", "value_literals", "constructor_literals")
READ_BY = ("incidence.py", "families.py")           # what decides a unit's file, with the unit's key


class Refused(SystemExit):
    def __init__(self, text):
        super().__init__(text if text.startswith("{") else "incidence.py: " + text)


def packed(doc):
    return (json.dumps(doc, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")


def closures(units, ids):
    """unit -> the units it reads names from: itself and what it imports, all the way (families.Population's rule)."""
    done = {}

    def close(u):
        if u in done:
            return done[u]
        done[u] = frozenset()
        acc = {u}
        for d in units[u].get("imports", ()):
            if d in at:
                acc |= close(d)
        done[u] = frozenset(acc)
        return done[u]
    at = set(ids)
    sys.setrecursionlimit(100000)
    for u in ids:
        close(u)
    return done


def unit_key(dump, units, u, closure, made):
    """What a unit's file depends on.  The dump's own key covers the unit's rows and those of every unit it imports; a
    dump without one (a test's) is keyed by those files themselves.  Which of the imported units were read is part of
    it: the dump keys a unit before it reads it, so a unit whose reading fails, or succeeds where it failed, changes what
    the units that import it resolve and none of their keys."""
    key = units[u].get("key") or [tree.file_sha(dump / units[x]["dump"]) for x in sorted(closure[u])]
    return tree.digest_obj([SCHEMA, made, u, key, sorted(closure[u])])


def rows_of(dump, row):
    with open(dump / row["dump"], encoding="utf-8") as f:
        return [json.loads(line) for line in f]


def unit_record(uid, row, rows, resolve):
    """The file of one unit.  `resolve(name)`: (unit id, place) of the constant the name denotes from this unit, or None."""
    import families
    A = families.Analysis
    for i, d in enumerate(rows):
        d["i"], d["unit"] = i, 0

    def local(name, unit):
        got = resolve(name)
        return got[1] if got and got[0] == uid else None
    # the rule of which row belongs to which is families.py's own, asked of this unit alone
    who = types.SimpleNamespace(pop=types.SimpleNamespace(decls=rows, resolve=local), owner=A.owner, outside=A.outside, generated=A.generated)
    A._roots(who)
    table, order, units = {}, [], [uid]

    def target(name):
        got = resolve(name)
        key = name if got is None else got
        if key not in table:
            if got is not None and got[0] not in units:
                units.append(got[0])
            table[key] = len(order)
            order.append(name if got is None else [units.index(got[0]), got[1]])
        return table[key]

    def named(part, keys):
        return sorted({target(c) for k in keys for c in (part or {}).get(k, ())})
    refs, spaces = [], []
    for d in rows:
        ctors = d.get("ctors") or ()
        lists = [named(d["type"], ["c"]), named(d.get("value"), ["c"]), sorted({t for c in ctors for t in named(c, ["c"])}),
                 named(d["type"], ["nl", "sl"]), named(d.get("value"), ["nl", "sl"]), sorted({t for c in ctors for t in named(c, ["nl", "sl"])})]
        refs.append([[k, *ts] for k, ts in enumerate(lists) if ts])
        spaces.append(sorted({n for part in (d["type"], d.get("value") or {}, *ctors) for n in part.get("ns", ())}))
    owner = [A.owner(d) for d in rows]
    return {"schema": SCHEMA, "unit": uid, "file": row.get("file"), "module": row.get("module"), "tier": row.get("tier"),
            "names": [d["name"] for d in rows], "kind": [d["kind"] for d in rows],
            "generated": [i for i, d in enumerate(rows) if A.generated(d)],
            "parent": [who.parent[i] for i in range(len(rows))],
            "owner": [None if p is None else target(p) for p in owner],
            "lines": [(d.get("range") or [None, None])[:2] for d in rows],
            "units": units, "targets": order, "refs": refs,
            **({"namespaces": spaces} if any(spaces) else {})}


def records(dump, kept=None):
    """The record of every unit of a dump that was read, and what describes them together: (unit ids in order, {unit: its
    file's bytes}, {unit: its record}, the manifest, the units read anew).  With `kept`, a unit's file is taken from there
    under the unit's key when it is there, and put there when it is not."""
    dump = pathlib.Path(dump)
    said = (dump / "INDEX.json").read_bytes()   # read once: what is parsed is what the manifest names
    index = json.loads(said)
    units = index.get("units") or {}
    ids = sorted(u for u, r in units.items() if r["state"] == "ok")
    closure = closures(units, ids)
    made = {n: tree.file_sha(HERE / n) for n in READ_BY}
    keys = {u: unit_key(dump, units, u, closure, made) for u in ids}
    kept = pathlib.Path(kept) if kept else None
    raw, docs, todo = {}, {}, []
    for u in ids:
        try:
            held = json.loads((kept / f"{keys[u]}.json").read_bytes()) if kept else None
            if held["kept_under"] != keys[u] or held["record"]["unit"] != u or held["record"]["schema"] != SCHEMA:
                raise ValueError                    # a file put under a name that is not its own
            docs[u], raw[u] = held["record"], packed(held["record"])
        except (OSError, TypeError, ValueError, KeyError):  # not kept, not a whole file, or not this unit's: the unit is read
            todo.append(u)
    rows = {u: rows_of(dump, units[u]) for u in todo}
    names = {u: docs[u]["names"] if u in docs else [d["name"] for d in rows[u]] for u in ids}
    by_name = {}
    for u in ids:                                   # in the order families.Population reads them, so the first is its first
        for i, n in enumerate(names[u]):
            by_name.setdefault(n, []).append((u, i))
    for u in todo:
        seen, mine = {}, closure[u]

        def resolve(name):
            if name not in seen:
                seen[name] = next((c for c in by_name.get(name, ()) if c[0] in mine), None)
            return seen[name]
        docs[u] = unit_record(u, units[u], rows.pop(u), resolve)
        raw[u] = packed(docs[u])
    try:
        if kept:
            kept.mkdir(parents=True, exist_ok=True)
            for u in todo:                          # whole or not at all: another reading of this dump may be at work here
                part = kept / f"{keys[u]}.{os.getpid()}.part"
                part.write_bytes(packed({"kept_under": keys[u], "record": docs[u]}))
                os.replace(part, kept / f"{keys[u]}.json")
            wanted = set(keys.values())
            for p in kept.glob("*.json"):           # one generation is kept: what this dump does not call for goes
                if p.stem not in wanted:
                    p.unlink()
    except OSError:
        pass                                        # a place that cannot be written: the units are read again next time
    counts = collections.Counter()
    for u in ids:
        d = docs[u]
        counts["constants"] += len(d["names"])
        counts["generated"] += len(d["generated"])
        counts["targets_outside"] += sum(1 for t in d["targets"] if isinstance(t, str))
        for rs in d["refs"]:
            for k, *ts in rs:
                counts[ROLES[k]] += len(ts)
    left = {u: r["state"] for u, r in sorted(units.items()) if r["state"] != "ok"}
    man = {"schema": SCHEMA, "roles": list(ROLES), "units": [[u, f"u/{k}.json", len(docs[u]["names"])] for k, u in enumerate(ids)],
           "counts": {"units": len(ids), **{k: counts[k] for k in ("constants", "generated", *ROLES, "targets_outside")}},
           "units_left_out": left, "complete": not left,
           "why_incomplete": [f"{len(left)} units were not read, and what their constants name is unknown"] if left else [],
           "foundation": index.get("foundation"), "sources": (index.get("build") or {}).get("sources"),
           "inputs": {"dump": tree.digest_obj(sorted(keys.items())), "index": hashlib.sha256(said).hexdigest()}, "generator": made}
    return ids, raw, docs, man, todo


def build(dump, out, kept=None, log=print):
    """Write the incidence of a dump.  Returns what was read anew and what was kept, which no file here records."""
    out = pathlib.Path(out)
    ids, raw, docs, man, todo = records(dump, kept)
    files = {f"u/{k}.json": raw[u] for k, u in enumerate(ids)}
    files["manifest.json"] = packed(man)
    files["files.json"] = packed({"files": {n: [len(b), hashlib.sha256(b).hexdigest()] for n, b in sorted(files.items())}})
    if out.exists():
        shutil.rmtree(out)
    for n, b in files.items():
        (out / n).parent.mkdir(parents=True, exist_ok=True)
        (out / n).write_bytes(b)
    said = {"units": len(ids), "read_anew": len(todo), "kept": len(ids) - len(todo), "constants": man["counts"]["constants"],
            "bytes": sum(map(len, files.values()))}
    log(json.dumps(said))
    return said


def listed(d):
    """{file: [size, sha]} of a directory that is the one its files.json describes, or a refusal."""
    d = pathlib.Path(d)
    files = (tree.read_json(d / "files.json") or {}).get("files")
    if not files:
        raise Refused(f"{d} holds no incidence: an edition made before there was one, or one whose making of it failed "
                      "(EDITION.json `stages.incidence`).  `dependencies.py` answers for the written declarations from the edition's graph")
    return files


class Incidence:
    """Every constant by one number, in the order of the dump.  `refs[i]`: {role: [target]}, a target a number or, for a
    constant outside the population, its name.  `parent`: the constant of the same unit it belongs to; `owner`: the one Lean
    says it was generated for, in whatever unit; `top`: somebody wrote it and could delete it."""
    twice = frozenset()                         # names `over` could not take from beneath: two constants there have them

    def __init__(self, d=None, verify=True, of=None):
        """From a directory `build` wrote, each file checked against files.json; or `of`, what `records` gave for a dump."""
        if of is None:
            d = pathlib.Path(d or EDITION)
            files = listed(d)
            said = (d / "manifest.json").read_bytes()
            if verify and ("manifest.json" not in files or hashlib.sha256(said).hexdigest() != files["manifest.json"][1]):
                raise Refused(f"{d / 'manifest.json'} is not the file the edition wrote")     # it says what is complete
            man = json.loads(said)
            if man.get("schema") != SCHEMA or man.get("roles") != list(ROLES):
                raise Refused(f"{d} is not an incidence in the roles read here")
            docs = []
            for u, name, count in man["units"]:
                b = (d / name).read_bytes()
                if verify and (name not in files or hashlib.sha256(b).hexdigest() != files[name][1]):
                    raise Refused(f"{d / name} is not the file the edition wrote")
                docs.append(json.loads(b))
        else:
            d, (ids, _, by_unit, man, _) = "the dump", of
            docs = [by_unit[u] for u in ids]
        self.about = man
        first, n = {}, 0
        for u, _, count in man["units"]:
            first[u] = n
            n += count
        self.units = [u for u, _, _ in man["units"]]
        self.first = first
        self.name, self.kind, self.unit, self.lines = [], [], [], []
        self.parent, self.owner, self.refs, self.generated = [], [], [], [False] * n
        self.spaces = {}
        for k, doc in enumerate(docs):
            if doc.get("unit") != self.units[k] or not set(doc["units"]) <= first.keys():
                raise Refused(f"{d} holds, for {self.units[k]}, a file of {doc.get('unit')} that names units it does not hold")
            base = first[doc["unit"]]
            to = [t if isinstance(t, str) else first[doc["units"][t[0]]] + t[1] for t in doc["targets"]]
            self.name += doc["names"]
            self.kind += doc["kind"]
            self.unit += [k] * len(doc["names"])
            self.lines += doc["lines"]
            self.parent += [None if p is None else base + p for p in doc["parent"]]
            self.owner += [None if o is None else to[o] for o in doc["owner"]]
            self.refs += [{ROLES[r]: [to[t] for t in ts] for r, *ts in rs} for rs in doc["refs"]]
            for i in doc["generated"]:
                self.generated[base + i] = True
            for i, ns in enumerate(doc.get("namespaces") or ()):
                if ns:
                    self.spaces[base + i] = ns
        self.docs = [{k: doc.get(k) for k in ("unit", "file", "module", "tier")} for doc in docs]
        if len(self.name) != n or any(isinstance(t, int) and not 0 <= t < n for rs in self.refs for ts in rs.values() for t in ts):
            raise Refused(f"{d} names a constant it does not hold")
        self.root = list(range(n))
        for i in range(n):
            j, hops = i, 0
            while self.parent[j] is not None and hops < 50:
                j, hops = self.parent[j], hops + 1
            self.root[i] = j
        self.top = [self.root[i] == i and not self.generated[i] and self.kind[i] not in ("constructor", "recursor", "quot") for i in range(n)]
        self.at = {}
        for i, name in enumerate(self.name):
            self.at.setdefault(name, []).append(i)

    def written(self, j):
        """The written declaration a constant belongs to, or None.  Lean realizes `f.eq_1` in the module that first unfolds
        f, so the owner of a generated part can stand in another unit than the part."""
        seen = set()
        while j is not None and j not in seen:
            seen.add(j)
            j = self.root[j]
            if self.top[j]:
                return j
            j = self.owner[j] if isinstance(self.owner[j], int) else None
        return None

    def said(self, i):
        d = self.docs[self.unit[i]]
        return {"name": self.name[i], "kind": self.kind[i], "module": d["module"], "file": d["file"], "tier": d["tier"],
                "line": self.lines[i][0], **({"generated": True} if self.generated[i] else {})}


def over(top, under):
    """One reading of two: `top`, with every constant it names outside itself taken from `under` where exactly one constant
    there has the name.  `top` is a file's closure compiled now and `under` an edition: what the file rests on in the
    foundation is followed there, and a name of `top` is `top`'s, whatever the edition holds under it."""
    n, m, twice = len(top.name), len(top.docs), set()

    def to(t):
        if not isinstance(t, str) or t in top.at:
            return t
        got = under.at.get(t, ())
        if len(got) > 1:
            twice.add(t)
        return n + got[0] if len(got) == 1 else t
    lift = lambda t: n + t if isinstance(t, int) else t
    j = object.__new__(Incidence)
    j.name, j.kind, j.lines = top.name + under.name, top.kind + under.kind, top.lines + under.lines
    j.unit, j.docs = top.unit + [m + u for u in under.unit], top.docs + under.docs
    j.parent = top.parent + [None if x is None else n + x for x in under.parent]
    j.owner = [to(o) for o in top.owner] + [lift(o) for o in under.owner]
    j.refs = ([{r: [to(t) for t in ts] for r, ts in rs.items()} for rs in top.refs]
              + [{r: [lift(t) for t in ts] for r, ts in rs.items()} for rs in under.refs])
    j.generated = top.generated + under.generated
    j.spaces = {**top.spaces, **{n + i: x for i, x in under.spaces.items()}}
    j.root, j.top = top.root + [n + r for r in under.root], top.top + under.top
    j.at = {**{k: [n + i for i in v] for k, v in under.at.items()}, **top.at}
    j.twice = frozenset(twice)
    why = [*top.about["why_incomplete"], *under.about["why_incomplete"]]
    if top.about.get("foundation") != under.about.get("foundation"):
        why.append(f"compiled on foundation {top.about.get('foundation')} and read beneath that on {under.about.get('foundation')}: "
                   "what it rests on there may not be what was read")
    j.about = {"complete": not why, "why_incomplete": why, "foundation": top.about.get("foundation"),
               "inputs": {"dump": [(x.about.get("inputs") or {}).get("dump") for x in (top, under)]}}
    return j


BIT = {"statement": 1, "body": 2, "proof": 4}
VIA = 8


def project(inc):
    """The reading dependencies.py and the edition's graph give: the written declarations, each with the written
    declarations it refers to, by layer (statement 1, body 2, proof 4; times 8 where only a generated part of it does).
    Returns (the written declarations' numbers, {from: {to: bits}} by place among them, how many constants outside the
    population each names, the generated parts that belong to no written declaration, by tier).  A part belongs to the
    declaration it was generated for wherever Lean realized it: `f.eq_1` stands in the unit that first unfolds `f`, and
    what it names is `f`'s.  Left out, and counted: what a part without a written owner names.  Left out: literals and
    namespaces."""
    tops = [i for i in range(len(inc.name)) if inc.top[i]]
    index = {i: k for k, i in enumerate(tops)}
    out, outside, unowned = [{} for _ in tops], [set() for _ in tops], collections.Counter()
    for i, refs in enumerate(inc.refs):
        me = index.get(inc.written(i))
        if me is None:
            unowned[inc.docs[inc.unit[i]]["tier"]] += 1
            continue
        own, kind = tops[me] == i, inc.kind[tops[me]]
        value = "proof" if kind == "theorem" else "body"
        parts = [("statement", refs.get("type", ())), ("statement", refs.get("constructors", ())), (value, refs.get("value", ()))]
        if not own and inc.kind[i] not in ("constructor", "recursor"):
            parts = [(value if kind not in ("structure", "inductive") else "statement", ts) for _, ts in parts]
        for layer, ts in parts:
            for t in ts:
                if isinstance(t, str):
                    outside[me].add(t)
                    continue
                j = inc.written(t)
                j = None if j is None else index[j]
                if j is not None and j != me:
                    out[me][j] = out[me].get(j, 0) | BIT[layer] * (1 if own else VIA)
    for es in out:
        for j, b in es.items():
            es[j] = b & ~((b & 7) * VIA)
    return tops, out, [len(s) for s in outside], dict(unowned)


def check(d):
    """Every way the directory differs from what its files.json and its own targets say."""
    d = pathlib.Path(d)
    try:
        files = listed(d)
    except Refused as e:
        return [str(e)]
    bad = [f"{n} is not the file listed" for n, (size, sha) in files.items()
           if not (d / n).is_file() or tree.file_sha(d / n) != sha]
    bad += [f"{p.relative_to(d)} is not listed" for p in d.rglob("*") if p.is_file() and p.relative_to(d).as_posix() not in {*files, "files.json"}]
    if not bad:
        try:
            inc = Incidence(d)
            want = inc.about["counts"]["constants"]
            if len(inc.name) != want:
                bad.append(f"{len(inc.name)} constants, where the manifest has {want}")
        except Refused as e:
            bad.append(str(e))
    return bad


def cmd_show(a):
    inc = Incidence(a.dir)
    hits = inc.at.get(a.name) or [i for n, ids in inc.at.items() if n.endswith("." + a.name) for i in ids]
    if not hits:
        raise Refused(json.dumps({"schema": SCHEMA, "name": a.name, "found": False,
                                  "why": "no compiled constant of the population has this name; that says nothing about Mathlib or Lean"}))
    if len({inc.name[i] for i in hits}) > 1:
        raise Refused(json.dumps({"schema": SCHEMA, "name": a.name, "found": False, "why": f"{len(hits)} constants end in it",
                                  "they": sorted({inc.name[i] for i in hits})[:20]}))
    back = collections.defaultdict(lambda: collections.defaultdict(list))
    want = set(hits)
    for i, refs in enumerate(inc.refs):
        for role, ts in refs.items():
            for t in ts:
                if t in want:
                    back[t][role].append(i)
    out = []
    for i in hits:
        w = inc.written(i)
        row = {**inc.said(i), "belongs_to": None if w is None or w == i else inc.name[w],
               "written": inc.top[i], "generated_for": inc.owner[i] if isinstance(inc.owner[i], str) or inc.owner[i] is None else inc.name[inc.owner[i]],
               "names": {}, "named_by": {}, "namespaces": inc.spaces.get(i, [])}
        for role, ts in inc.refs[i].items():
            inside = sorted(inc.name[t] for t in ts if isinstance(t, int))
            outside = sorted(t for t in ts if isinstance(t, str))
            row["names"][role] = {"count": len(ts), "in_the_population": inside[:a.limit], "outside": outside[:a.limit],
                                  "truncated": len(inside) > a.limit or len(outside) > a.limit}
        for role, js in back[i].items():
            who = sorted({inc.name[j] for j in js})
            row["named_by"][role] = {"count": len(who), "constants": who[:a.limit], "truncated": len(who) > a.limit}
        out.append(row)
    return {"schema": SCHEMA, "name": a.name, "found": True, "complete": inc.about["complete"], "why_not": inc.about["why_incomplete"],
            "constants": out, "means": "every constant named, generated parts and literals apart, nothing folded: for the written "
                                       "declarations it rests on or is used by, `dependencies.py uses | used-by`"}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build")
    b.add_argument("--dump")
    b.add_argument("--out", required=True)
    b.add_argument("--kept")
    c = sub.add_parser("check")
    c.add_argument("dir")
    for name in ("about", "show"):
        s = sub.add_parser(name)
        s.add_argument("--dir")
        if name == "show":
            s.add_argument("name")
            s.add_argument("--limit", type=int, default=40)
    a = ap.parse_args(argv)
    if a.cmd == "build":
        import finder
        build(a.dump or finder.DUMP, a.out, a.kept)
        return 0
    if a.cmd == "check":
        bad = check(a.dir)
        print("\n".join(bad[:40]) or "every file is the one files.json describes")
        return 1 if bad else 0
    if a.cmd == "about":
        d = pathlib.Path(a.dir or EDITION)
        listed(d)
        man = tree.read_json(d / "manifest.json")
        print(json.dumps({k: man[k] for k in ("schema", "roles", "counts", "units_left_out", "complete", "why_incomplete", "foundation", "inputs")}, indent=1))
        return 0
    print(json.dumps(cmd_show(a), ensure_ascii=False, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
