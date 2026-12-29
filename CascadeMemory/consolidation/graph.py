#!/usr/bin/env python3
"""The corpus as linked declarations, in small files a page can fetch one at a time: what the Atlas and the Explorer read.

    graph.py build [--facts DIR] [--from WHERE] [--sources DIR] [--out DIR]
                               every written declaration, adopted and developing, with its edges both ways
    graph.py room ID --out DIR     the same files for a controlled population, made from what its reader is given and nothing else
    graph.py check DIR             every file is the one the manifest describes, and the edges agree in both directions

The edges are `dependencies.py`'s and the rest is `facts.py`'s; nothing here reads Lean a second time.  Files:

    manifest.json   what this is of: counts, layers, what is left out and why, the digest of every input and tool
    files.json      every other file with its size and SHA-256
    modules.json    modules in order, with counts; module links by layer; the import edges Lean records
    names.json      every declaration's name, kind and standing, by id, and how many constants outside the population it refers to
    uses.json       every edge at once, for a reader that follows them through the whole corpus
    words.json      which modules use a word in their comments and docstrings, so that a question in ordinary words finds them
    groups.json     groupings to draw: by module name, and clusters computed from the references.  No grouping is a dependency
    m/K.json        one module's declarations in full, with `uses` and `used_by`, and the module comments between them (`notes`)
    s/K.json        their Lean text, proofs included

A declaration's id is its place in names.json: modules by name, each in the order it is written.  Ids belong to one `view` (the
digest every file carries); a name lasts longer, so links are made of names.

An edge is [id, bits].  1 statement, 2 definition, 4 proof: the declaration itself refers to the other there.  8, 16, 32 are the
same three where only parts Lean generated for it do, and are the declaration's own uses all the same.  Constants of Mathlib and
Lean are counted and not followed.

Nothing is filled in from another population.  What was not read, is cut short or has no text is counted in the manifest."""
import argparse
import collections
import gzip
import hashlib
import json
import math
import pathlib
import re
import shutil
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402
import views  # noqa: E402

SCHEMA = "CASCADE-GRAPH-1"
TOOLS = ("graph.py", "dependencies.py", "incidence.py", "families.py", "finder.py", "tree.py", "views.py")
KINDS = ("theorem", "definition", "abbrev", "instance", "structure", "inductive", "opaque", "axiom", "wanted")
STANDINGS = ("adopted", "developing", "wanted")
BITS = {"statement": 1, "definition": 2, "proof": 4, "generated_statement": 8, "generated_definition": 16, "generated_proof": 32}
LINK = ["from", "to", "statement", "definition", "proof", "generated_only"]
PLACED = 160                    # the groups of a grouping that get a place, largest first
KEPT = ("sig", "value", "parts", "doc", "established", "axioms", "sorry", "roles", "assumes", "rests_on_open", "specializes",
        "witness_for", "form", "denies", "private", "size", "line", "end")


# -- one row per declaration, from either source

def corpus_rows(g, facts_dir, text_of=None):
    """(rows in reading order, what is missing).  A row: the kept facts, `name`, `kind`, `module`, `standing`, `file`, and `uses` as {name: bits}."""
    F = {}
    with (facts_dir / "facts.jsonl").open(encoding="utf-8") as fh:
        for line in fh:
            r = json.loads(line)
            F.setdefault(r["name"], r)
    wanted = json.loads((facts_dir / "wanted.json").read_text(encoding="utf-8"))
    order = sorted(set(g.at.values()), key=lambda i: (g.rows[i]["module"] or "", g.rows[i]["line"] or 0, g.names[i]))
    rows, absent = [], []
    for i in order:
        n, r = g.names[i], g.rows[i]
        f = F.get(n)
        if f is None:
            absent.append(n)
        f = f or {}
        kind = f.get("kind") or r["kind"]
        row = {"name": n, "kind": kind, "module": r["module"] or "", "file": r["file"],
               "standing": "wanted" if kind == "wanted" else "adopted" if r["tier"] == "foundation" else "developing",
               **{k: f[k] for k in KEPT if f.get(k) not in (None, "-")}, "line": r["line"], "end": r["end"],
               "outside": {"count": r.get("outside") or 0, "statement": f.get("outside") or []}, "uses": {g.names[j]: b for j, b in g.out[i].items()}}
        if kind == "wanted" and n in wanted:
            row["wanted"] = {k: v for k, v in wanted[n].items() if v and k not in ("name", "file", "line", "module")}
        if text_of:
            t = text_of(r)
            if t:
                row["source"] = t
        rows.append(row)
    return rows, {"without_facts": absent, "names_declared_twice": len(g.names) - len(g.at)}


def room_rows(doc):
    """The same rows from a room's reader table: nothing that is not in the table can be in the view."""
    layer = {"statement": 1, "body": 2, "proof": 4}
    rows = []
    for r in doc["declarations"]:
        uses = {}
        for name, ns in (r.get("uses") or {}).items():
            for n in ns:
                uses[n] = uses.get(n, 0) | layer[name]
        rows.append({"name": r["name"], "kind": r["kind"], "module": r["module"] or "", "standing": None, "uses": uses,
                     **{k: r[k] for k in ("sig", "value", "parts", "doc", "established", "source") if r.get(k)}})
    return sorted(rows, key=lambda r: r["module"])                 # the table's order within a module


class Sources:
    """The Lean files a graph was compiled from: the corpus's here (only if they are the ones that were read) and the foundation's."""

    def __init__(self, foundation, corpus=True):
        self.foundation, self.corpus, self.files = foundation and pathlib.Path(foundation), corpus, {}

    def file(self, name):
        if name not in self.files:
            path = (self.foundation and self.foundation / name.split("NATIVE/LEAN/", 1)[1]) if name.startswith("Cascade:") else self.corpus and tree.REPO / name
            self.files[name] = path.read_text(encoding="utf-8").split("\n") if path and path.is_file() else None
        return self.files[name]

    def text(self, r):
        """A declaration's own lines, or None where its file is not here."""
        lines = self.file(r["file"] or "")
        return "\n".join(lines[r["line"] - 1:r["end"]]) if lines and r["line"] and r["end"] else None

    def comments(self, name):
        """[line, text] of every module comment of a file, the opening one first; none where the file is not here."""
        raw = "\n".join(self.file(name or "") or ())
        return [[raw.count("\n", 0, m.start()) + 1, m.group(1).strip()] for m in re.finditer(r"/-!(.*?)-/", raw, re.S)]

    def imports(self, files):
        """module -> {inside, outside} from the import lines of `files` (module -> file), or None when one of them is not here."""
        if not all(self.file(f or "") for f in files.values()):
            return None
        named = {m: {n for *_, n in tree.import_spans("\n".join(self.file(f)))} for m, f in files.items()}
        return {m: {"inside": sorted(ns & files.keys()), "outside": sorted(ns - files.keys())} for m, ns in named.items()}


# -- groupings

def clusters(n, edges, rounds=12):
    """Groups of declarations that refer to one another more than to the rest: modularity, climbed by moving one node at a
    time and then whole groups (Louvain), in a fixed order.  A reference to something widely used says little, and counts for
    1/sqrt of its number of users.  Returns the levels, finest first, each a list: node -> group."""
    users = collections.Counter(j for _, j in edges)
    near = [{} for _ in range(n)]
    for i, j in edges:
        w = 1 / math.sqrt(users[j])
        near[i][j] = near[i].get(j, 0) + w
        near[j][i] = near[j].get(i, 0) + w
    member, loops, levels = list(range(n)), [0.0] * n, []
    while True:
        size = len(near)
        degree = [math.fsum(near[i].values()) + loops[i] for i in range(size)]
        whole = math.fsum(degree) or 1.0
        com, total = list(range(size)), degree[:]
        for _ in range(rounds):
            moved = 0
            for i in range(size):
                here, to = com[i], {}
                for j, w in near[i].items():
                    to[com[j]] = to.get(com[j], 0) + w
                total[here] -= degree[i]
                best, gain = here, to.get(here, 0) - total[here] * degree[i] / whole
                for c in sorted(to):
                    x = to[c] - total[c] * degree[i] / whole
                    if x > gain + 1e-12:
                        best, gain = c, x
                total[best] += degree[i]
                if best != here:
                    com[i] = best
                    moved += 1
            if moved <= size // 1000:
                break
        ids = {c: k for k, c in enumerate(dict.fromkeys(com))}
        if len(ids) == size:
            return levels
        com = [ids[c] for c in com]
        member = [com[m] for m in member]
        levels.append(member)
        after, loop = [{} for _ in ids], [0.0] * len(ids)
        for i in range(size):
            a = com[i]
            loop[a] += loops[i]
            for j, w in near[i].items():
                b = com[j]
                if a == b:
                    loop[a] += w
                else:
                    after[a][b] = after[a].get(b, 0) + w
        near, loops = after, loop


def links(edges, of):
    """[a, b, statement, definition, proof, generated only] between different groups: pairs of declarations, by where the one names the other."""
    acc = {}
    for i, j, b in edges:
        x, y = of[i], of[j]
        if x == y or x is None or y is None:
            continue
        c = acc.setdefault((x, y), [0, 0, 0, 0])
        c[0] += b & 1
        c[1] += b >> 1 & 1
        c[2] += b >> 2 & 1
        c[3] += not b & 7
    return [[x, y, *c] for (x, y), c in sorted(acc.items())]


def grouping(ident, title, basis, how, keys, edges, label=str, finer=None):
    """`keys`: a declaration's group, by id.  Groups are numbered largest first."""
    size = collections.Counter(keys)
    order = sorted(size, key=lambda k: (-size[k], str(k)))
    at = {k: i for i, k in enumerate(order)}
    of = [at[k] for k in keys]
    between = links(edges, of)
    groups = [{"label": label(k), "size": size[k]} for k in order]
    top = min(PLACED, len(order))
    pull = {a: {} for a in range(top)}
    for a, b, *c in between:
        if a < top and b < top:
            pull[a][b] = sum(c)
    pos, rad = views.places({i: groups[i]["size"] for i in range(top)}, pull)
    for i in range(top):
        groups[i].update(x=round(pos[i][0], 1), y=round(pos[i][1], 1), r=round(rad[i], 1))
    inside = [0] * len(order)
    for i, j, _ in edges:
        inside[of[i]] += of[i] == of[j]
    for g, k in zip(groups, inside):
        g["inside"] = k
    return {"id": ident, "title": title, "basis": basis, "how": how, "groups": groups, "of": of, "links": between, **({"finer": finer} if finer else {})}


def groupings(rows, edges):
    def part(m, k):
        p = [x for x in m.split(".") if x not in ("CascadeMemory", "Cascade")]
        return ".".join(p[:k]) or "Cascade"
    out = [grouping("development", "Developments", "module names", "The first part of a module's name. A naming choice of its authors.",
                    [part(r["module"], 1) for r in rows], edges, finer="part"),
           grouping("part", "Parts of developments", "module names", "The first two parts of a module's name.",
                    [part(r["module"], 2) for r in rows], edges, finer="module")]
    levels = clusters(len(rows), [(i, j) for i, j, _ in edges])
    chosen = [(levels[-1], "cluster", "Clusters")] + ([(levels[0], "cluster-fine", "Small clusters")] if len(levels) > 1 else []) if levels else []
    users = collections.Counter(j for _, j, _ in edges)
    for of, ident, title in chosen:
        inner = collections.Counter(j for i, j, _ in edges if of[i] == of[j])
        head = {}
        for i, r in enumerate(rows):
            if r["kind"] != "instance" and not r.get("private"):
                head.setdefault(of[i], []).append((r["kind"] == "theorem", -inner[i], -users[i], i))
        name = {k: views.short(rows[min(v)[3]]["name"]) for k, v in head.items()}
        out.append(grouping(ident, title, "references", "Computed: declarations that refer to one another more than to the rest (modularity; a widely used "
                            "declaration counts for less). Named by the construction its members use most. Not a dependency, a subject or an ancestry.",
                            of, edges, label=lambda k: f"around {name[k]}" if k in name else "unnamed",  # noqa: B023
                            finer="cluster-fine" if ident == "cluster" and len(levels) > 1 else None))
    return out


# -- the files

def title_of(text):
    return views.one_line(next((x.strip("# ").strip() for x in (text or "").split("\n") if x.strip("# ").strip()), ""), 160)


def word_index(texts):
    """word -> the modules whose text uses it, as steps from one to the next.  A word of more than a quarter of them finds nothing."""
    at = {}
    for k, text in enumerate(texts):
        for w in sorted(set(re.findall(r"[^\W\d_]{3,}", text.lower()))):
            at.setdefault(w, []).append(k)
    return {w: [b - a for a, b in zip([0, *ks], ks)] for w, ks in sorted(at.items()) if len(ks) <= max(4, len(texts) // 4)}


def compose(rows, view, about, headers=None, imports=None, notes=None):
    """name -> JSON value of every file but files.json.  `imports`: module -> {module: 1}, and the outside ones by name;
    `headers` and `notes`: file -> its opening comment, and [line, text] of the later ones."""
    headers, notes = headers or {}, notes or {}
    at = {r["name"]: i for i, r in enumerate(rows)}
    if len(at) != len(rows):
        raise SystemExit("a name stands twice in one view")
    uses = [sorted((at[n], b) for n, b in r["uses"].items() if n in at) for r in rows]
    used = [[] for _ in rows]
    for i, es in enumerate(uses):
        for j, b in es:
            used[j].append((i, b))
    edges = [(i, j, b) for i, es in enumerate(uses) for j, b in es]
    mods, first = [], []
    for i, r in enumerate(rows):
        if not mods or mods[-1] != r["module"]:
            mods.append(r["module"])
            first.append(i)
    if len(set(mods)) != len(mods):
        raise SystemExit("the rows are not in module order")
    mod_at, ends = {m: k for k, m in enumerate(mods)}, [*first[1:], len(rows)]
    files, cards, said = {}, [], []
    lost = collections.Counter()
    for k, m in enumerate(mods):
        ds, src = [], {}
        for i in range(first[k], ends[k]):
            r = rows[i]
            d = {"id": i, **{x: v for x, v in r.items() if x not in ("module", "file", "uses", "source")}, "uses": uses[i], "used_by": used[i]}
            if r.get("source"):
                src[i] = r["source"]
            missing = [w for w, gone in (("statement", not r.get("sig")), ("text", not r.get("source")),
                                         ("definition value", r["kind"] in ("definition", "abbrev", "instance") and not r.get("value"))) if gone]
            if missing:
                d["missing"] = missing
                lost.update(missing)
            ds.append(d)
        file = rows[first[k]].get("file")
        head, later = headers.get(file), notes.get(file)
        said.append(" ".join([head or "", *(t for _, t in later or ()), *(d["doc"] for d in ds if d.get("doc"))]))
        files[f"m/{k}.json"] = {"view": view, "module": k, "name": m, "file": file, **({"header": head} if head else {}),
                               **({"notes": later} if later else {}), "declarations": ds}
        files[f"s/{k}.json"] = {"view": view, "module": k, "name": m, "file": file, "text": src}
        ext = sorted((imports or {}).get(m, {}).get("outside", ()))
        cards.append({"name": m, "first": first[k], "count": ends[k] - first[k], "kinds": dict(collections.Counter(d["kind"] for d in ds)),
                      "standing": dict(collections.Counter(d["standing"] for d in ds if d["standing"])), **({"title": title_of(head)} if head else {}),
                      "open": sum(1 for d in ds if (d.get("wanted") or {}).get("state") in ("open", "undecided")),
                      **({"outside_imports": ext} if ext else {})})
    of = [mod_at[r["module"]] for r in rows]
    files["modules.json"] = {"view": view, "modules": cards, "link_columns": LINK, "links": links(edges, of), "imports": sorted(
        [k, mod_at[x]] for m, k in mod_at.items() for x in (imports or {}).get(m, {}).get("inside", ()) if x in mod_at) if imports is not None else None}
    files["names.json"] = {"view": view, "kinds": KINDS, "standings": STANDINGS, "names": [r["name"] for r in rows],
                           "kind": [KINDS.index(r["kind"]) if r["kind"] in KINDS else None for r in rows],
                           "standing": [STANDINGS.index(r["standing"]) if r["standing"] else None for r in rows],
                           "first": first, **({"outside": [r["outside"]["count"] for r in rows]} if all("outside" in r for r in rows) else {})}
    files["uses.json"] = {"view": view, "row": "[step to the next id, bits, …] for each declaration by id: what it refers to",
                          "uses": [[x for (j, b), (before, _) in zip(es, [(0, 0), *es]) for x in (j - before, b)] for es in uses]}
    files["words.json"] = {"view": view, "row": "word: steps from one module that uses it to the next", "words": word_index(said)}
    files["groups.json"] = {"view": view, "link_columns": LINK, "groupings": groupings(rows, edges)}
    layer = {n: sum(1 for *_, b in edges if b & v) for n, v in BITS.items()}
    layer["generated_only"] = sum(1 for *_, b in edges if not b & 7)
    empty = [m for m in (imports or {}) if m not in mod_at]
    files["manifest.json"] = {
        "schema": SCHEMA, "view": view, "bits": BITS, **about,
        "counts": {"declarations": len(rows), "modules": len(mods), "edges": len(edges), "edges_by_layer": layer,
                   "kinds": dict(collections.Counter(r["kind"] for r in rows)),
                   "standing": dict(collections.Counter(r["standing"] for r in rows if r["standing"])),
                   "imports": len(files["modules.json"]["imports"] or ())},
        "missing": {**dict(sorted(lost.items())), **({"import edges": "not in what this was read from"} if imports is None else {}),
                    **({"modules without a declaration": len(empty)} if empty else {})},
        "groupings": [{k: x[k] for k in ("id", "title", "basis", "how")} | {"groups": len(x["groups"])} for x in files["groups.json"]["groupings"]]}
    return files


def packed(doc):
    return (json.dumps(doc, ensure_ascii=False, separators=(",", ":")) + "\n").encode("utf-8")


def write(out, files):
    out = pathlib.Path(out)
    if out.exists():
        shutil.rmtree(out)
    raw = {n: packed(d) for n, d in files.items()}
    raw["files.json"] = packed({"view": files["manifest.json"]["view"], "files": {n: [len(b), hashlib.sha256(b).hexdigest()] for n, b in sorted(raw.items())}})
    for n, b in raw.items():
        (out / n).parent.mkdir(parents=True, exist_ok=True)
        (out / n).write_bytes(b)
    return {"files": len(raw), "bytes": sum(map(len, raw.values())), "largest": max((len(b), n) for n, b in raw.items())}


def imports_of(where):
    """module -> {inside, outside} from a dump's own record: what Lean had imported."""
    units = tree.read_json(pathlib.Path(where) / "INDEX.json").get("units")
    if not units:
        return None
    return {u["module"]: {"inside": sorted({units[x]["module"] for x in u.get("imports", ())} - {u["module"]}), "outside": u.get("external_imports") or []}
            for _, u in sorted(units.items()) if u["state"] == "ok"}


def build(facts_dir, out, where=None, foundation=None, log=print):
    import dependencies as D
    g = D.load(where)
    facts_dir = pathlib.Path(facts_dir)
    dump = None
    if g.about["from"] == "dump":
        import finder
        dump = pathlib.Path(where) if where not in (None, "dump") else finder.DUMP
    same = D.freshness(g)["checkout_is_what_was_read"] is True
    src = Sources(foundation, same)
    rows, gone = corpus_rows(g, facts_dir, src.text)
    whole, why = D.standing(g)
    if not same:
        whole, why = False, [*why, "the Lean files here are not the ones that were read, so the corpus's text is left out"]
    if gone["without_facts"]:
        whole, why = False, [*why, f"{len(gone['without_facts'])} declarations have no facts: the graph and the facts are of different builds"]
    comments = {f: src.comments(f) for f in sorted({r["file"] or "" for r in rows})}
    inputs = {"references": D.identity(g)["digest"], **{n: tree.file_sha(facts_dir / n) for n in ("facts.jsonl", "wanted.json", "headers.json") if (facts_dir / n).is_file()},
              "text": tree.digest_obj([r.get("source") for r in rows]), "comments": tree.digest_obj(comments)}
    made = {n: tree.file_sha(HERE / n) for n in TOOLS}
    ab = g.about
    about = {"population": {"scope": "every declaration somebody wrote in the adopted foundation and the developing corpus", "masked": False,
                            "units_read": (ab.get("units") or 0) - len(ab["units_left_out"]), "units_left_out": ab["units_left_out"],
                            "generated_parts_without_an_owner": ab.get("generated_parts_without_an_owner") or {},
                            "names_declared_twice": gone["names_declared_twice"], "declarations_without_facts": gone["without_facts"][:50]},
             "layers": {"exact": ab["layers"] == "exact", "read_from": ab["from"], "shown": ["statement", "definition", "proof"], "limits": ab.get("limits") or []},
             "complete": whole, "why_incomplete": why, "foundation": ab.get("foundation"), "inputs": inputs, "generator": made}
    view = tree.digest_obj([inputs, made])[:16]
    headers = {**{f: c[0][1] for f, c in comments.items() if c}, **(tree.read_json(facts_dir / "headers.json") if (facts_dir / "headers.json").is_file() else {})}
    said = write(out, compose(rows, view, about, headers, imports_of(dump) if dump else src.imports({r["module"]: r["file"] for r in rows}),
                              {f: c[1:] for f, c in comments.items()}))
    log(json.dumps({"view": view, "declarations": len(rows), "complete": whole, **said}))
    return said


def build_room(table, out, log=print):
    """`table`: a room's reader/table.json.gz.  The view says it is a selection, and nothing about what it leaves out."""
    raw = pathlib.Path(table).read_bytes()
    doc = json.loads(gzip.decompress(raw))
    shown = [{"body": "definition"}.get(x, x) for x in doc["shown"]["layers"]]
    about = {"population": {"scope": doc["note"], "masked": True}, "layers": {"exact": False, "read_from": "a selection", "shown": shown,
             "limits": ["uses by generated parts are not told apart from a declaration's own"]},
             "complete": False, "why_incomplete": ["this is a selection"], "inputs": {"table": hashlib.sha256(raw).hexdigest()},
             "generator": {"graph.py": tree.file_sha(HERE / "graph.py"), "views.py": tree.file_sha(HERE / "views.py")}}
    said = write(out, compose(room_rows(doc), tree.digest_obj([about["inputs"], about["generator"]])[:16], about))
    log(json.dumps(said))
    return said


def check(directory):
    """Every way the directory differs from what its manifest and its own edges say."""
    d = pathlib.Path(directory)
    listed = tree.read_json(d / "files.json")
    if not listed.get("files"):
        return ["files.json is missing or empty"]
    bad = [f"{n} is not the file that was written" for n, (_, sha) in listed["files"].items() if not (d / n).is_file() or tree.file_sha(d / n) != sha]
    bad += [f"{p.relative_to(d)} is not listed" for p in d.rglob("*") if p.is_file() and p.relative_to(d).as_posix() not in {*listed["files"], "files.json"}]
    if bad:
        return bad
    out, into, n = set(), set(), 0
    for name in listed["files"]:
        doc = tree.read_json(d / name)
        if doc.get("view") != listed["view"]:
            bad.append(f"{name} belongs to another view")
        if name.startswith("m/"):
            for x in doc["declarations"]:
                n += 1
                out |= {(x["id"], j, b) for j, b in x["uses"]}
                into |= {(i, x["id"], b) for i, b in x["used_by"]}
    whole = set()
    for i, row in enumerate(tree.read_json(d / "uses.json")["uses"]):
        j = 0
        for step, b in zip(row[::2], row[1::2]):
            j += step
            whole.add((i, j, b))
    if out != whole:
        bad.append(f"{len(out ^ whole)} edges of uses.json and of the modules differ")
    counts = tree.read_json(d / "manifest.json")["counts"]
    if out != into:
        bad.append(f"{len(out ^ into)} edges stand on one side only")
    if (n, len(out)) != (counts["declarations"], counts["edges"]):
        bad.append(f"{n} declarations and {len(out)} edges, where the manifest has {counts['declarations']} and {counts['edges']}")
    return bad


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b, r, k = sub.add_parser("build"), sub.add_parser("room"), sub.add_parser("check")
    b.add_argument("--facts", default=str(tree.DATA / "facts"))
    b.add_argument("--from", dest="where")
    b.add_argument("--sources", help="the adopted foundation's Lean files (default: those of the build in use)")
    b.add_argument("--out", default=str(tree.DATA / "graph"))
    r.add_argument("id")
    r.add_argument("--out", required=True)
    k.add_argument("dir")
    a = ap.parse_args(argv)
    if a.cmd == "build":
        build(a.facts, a.out, a.where, a.sources or tree.lean_env()[3])
        return 0
    if a.cmd == "room":
        import room
        build_room(room.home_of(a.id)[0] / "reader" / "table.json.gz", a.out)
        return 0
    bad = check(a.dir)
    print("\n".join(bad[:40]) or "every file is the one the manifest describes")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
