"""Returns of subjects along dependency paths, on the declaration graph of a corpus.

    returns.py example                                  the hand-checkable graphs, checked against plain enumeration of paths
    returns.py graph DUMP -o GRAPH.json                 make the graph from a consolidation dump (finder.py dump)
    returns.py count GRAPH.json [--foundation] [--seeds N] [--json O]
                                                        the counts below, and the controls with N seeds

A path runs from supplier to client.  Its word is the sequence of visible labels with equal neighbours collapsed.  A
vertex without a label is hidden: paths go through it and it adds no letter.

    inherited   vertices with a return somewhere in their ancestry (A … B … A, at the vertex or before it)
    crossing    labelled A, with an immediate predecessor, of another label or hidden, that has A behind another label
    strict      labelled A, whose nearest visible supplier along some path has another label and A behind that
    depth       the most changes of label on a path
    ABA, ABAB   ordered pairs (A, B) for which some path has these letters after dropping every third label (projected),
                or as neighbours in its word (contiguous)

Layers: S what statements name, B what definition bodies and constructor types name, P what proofs name.
Standard library only."""
import argparse, collections, itertools, json, pathlib, random, sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from import_census import components  # noqa: E402


# ---------------------------------------------------------------- scans.  pred[v]: predecessors; vertices in topological order

def returns(n, pred, lab):
    """(inherited, crossing, strict) as sets of vertices, and for each vertex its behind-another-label set."""
    seen, back, near = [0] * n, [0] * n, [None] * n
    inherited, crossing, strict = set(), set(), set()
    for v in range(n):
        s = b = 0
        nv = {}                              # nearest visible label -> labels behind a different label on such paths
        for u in pred[v]:
            s |= seen[u]; b |= back[u]
            for l, m in near[u].items():
                nv[l] = nv.get(l, 0) | m
        a = lab[v]
        if a is None:
            seen[v], back[v], near[v] = s, b, nv
            continue
        bit = 1 << a
        if b & bit:
            inherited.add(v)
        if any(lab[u] != a and back[u] & bit for u in pred[v]):
            crossing.add(v)
        if any(l != a and m & bit for l, m in nv.items()):
            strict.add(v)
        seen[v], back[v] = s | bit, b | (s & ~bit)
        near[v] = {a: _behind(nv, a)}
    return inherited, crossing, strict, back


def _behind(nv, a):
    m = 0
    for l, x in nv.items():
        m |= x | (1 << l)
    return m


def depth(n, pred, lab):
    """The most label changes on a path, keeping the best score for each last label."""
    best, top = [None] * n, 0
    for v in range(n):
        d = {}
        for u in pred[v]:
            for l, x in best[u].items():
                if d.get(l, -1) < x:
                    d[l] = x
        a = lab[v]
        if a is not None:
            d = {a: max([0] + [x + (l != a) for l, x in d.items()])}
            top = max(top, d[a])
        best[v] = d
    return top


def pair_words(n, pred, lab, letters, contiguous):
    """Ordered pairs (first, other) with an alternating word of that many letters, and the longest alternation."""
    best, top = [None] * n, collections.Counter()
    # best[v]: (last label, other label) -> length; its parity says which of the two comes first
    for v in range(n):
        d, a = {}, lab[v]
        for u in pred[v]:
            for k, x in best[u].items():
                if d.get(k, 0) < x:
                    d[k] = x
        if a is not None:
            e = {}
            for (l, o), x in d.items():
                if l == a:
                    e[l, o] = max(e.get((l, o), 0), x)          # a run of a goes on
                elif o == a:
                    e[a, l] = max(e.get((a, l), 0), x + 1)      # switch
                    if not contiguous:
                        e[l, o] = max(e.get((l, o), 0), x)
                elif not contiguous:
                    e[l, o] = max(e.get((l, o), 0), x)
                if l != a:
                    e[a, l] = max(e.get((a, l), 0), 2)
            e[a, None] = 1
            d = e
        best[v] = d
        for (l, o), x in d.items():
            if o is not None:
                first = l if x % 2 else o
                other = o if x % 2 else l
                if top[first, other] < x:
                    top[first, other] = x
                if top[other, first] < x - 1:
                    top[other, first] = x - 1
    return {k for k, x in top.items() if x >= letters}, max(top.values(), default=1)


def abca(n, pred, lab):
    """Distinct three-label words, and words that return through two other labels (A B C A), over neighbours in the word."""
    best, words = [None] * n, set()
    for v in range(n):
        d = set().union(*(best[u] for u in pred[v])) if pred[v] else set()
        a = lab[v]
        if a is not None:
            d = {(w if w and w[-1] == a else (w + (a,)))[-3:] for w in d} | {(a,)}
        best[v] = d
        words |= {w for w in d if len(w) == 3}
    four = set()
    for v in range(n):
        a = lab[v]
        if a is not None:
            for u in pred[v]:
                four |= {w + (a,) for w in best[u] if len(w) == 3 and w[-1] != a}
    return words, {w for w in four if w[0] == w[3] and len(set(w)) == 3}


# ---------------------------------------------------------------- plain enumeration, for the check

def brute(n, pred, lab):
    words = [set() for _ in range(n)]
    for v in range(n):
        ws = {()} | set().union(*(words[u] for u in pred[v]), set())
        a = lab[v]
        words[v] = {w if a is None or (w and w[-1] == a) else w + (a,) for w in ws}
    inh = {v for v in range(n) if lab[v] is not None and any(
        w.count(lab[v]) > 1 for w in words[v])}
    stri = {v for v in range(n) if lab[v] is not None and any(
        (w and w[-1] != lab[v] and lab[v] in w) for u in pred[v] for w in words[u])}
    dep = max((len(w) - 1 for ws in words for w in ws if w), default=0)
    cont = lambda k: {(w[i], w[i + 1]) for ws in words for w in ws for i in range(len(w) - k + 1)
                      if all(w[i + j] == w[i + j % 2] for j in range(k))}

    def project(w, p):
        r = []
        for x in w:
            if x in p and (not r or r[-1] != x):
                r.append(x)
        return r
    ls = sorted({l for l in lab if l is not None})
    proj = lambda k: {(a, b) for a in ls for b in ls if a != b and any(
        len(r) >= k + (r[0] != a) for ws in words for w in ws for r in [project(w, (a, b))] if r)}
    return inh, stri, dep, cont, proj


def example():
    A, B, C = 0, 1, 2
    graphs = {                                                # labels in supplier-first order, edges
        "A→B→A": ([A, B, A], [(0, 1), (1, 2)]),
        "A→B, B→A apart": ([A, B, B, A], [(0, 1), (2, 3)]),
        "A→B→A→B": ([A, B, A, B], [(0, 1), (1, 2), (2, 3)]),
        "A→B→A→A": ([A, B, A, A], [(0, 1), (1, 2), (2, 3)]),
        "ABCABC": ([A, B, C, A, B, C], [(i, i + 1) for i in range(5)]),
        "A,C,B,A,B": ([A, C, B, A, B], [(i, i + 1) for i in range(4)]),
        "hidden between A→B→·→A": ([A, B, None, A], [(0, 1), (1, 2), (2, 3)]),
        "an old return passes a hidden vertex, A→B→A→·→A": ([A, B, A, None, A], [(i, i + 1) for i in range(4)]),
    }
    for name, (lab, es) in graphs.items():
        n = len(lab); pred = [[u for u, w in es if w == v] for v in range(n)]
        i, c, s, _ = returns(n, pred, lab)
        w3, w4 = abca(n, pred, lab)
        print(f"{name:50s} inherited {len(i)} crossing {len(c)} strict {len(s)} depth {depth(n, pred, lab)}",
              "ABA", len(pair_words(n, pred, lab, 3, True)[0]), "ABAB", len(pair_words(n, pred, lab, 4, True)[0]),
              "projected ABAB", len(pair_words(n, pred, lab, 4, False)[0]), "ABCA", len(w4))
    rng, bad = random.Random(45), 0
    for t in range(3000):
        n = rng.randint(1, 9)
        lab = [rng.choice([None, 0, 1, 2, 3][: rng.randint(2, 5)]) for _ in range(n)]
        pred = [[u for u in range(v) if rng.random() < .35] for v in range(n)]
        inh, stri, dep, cont, proj = brute(n, pred, lab)
        i, c, s, _ = returns(n, pred, lab)
        ok = (i == inh and s == stri and s <= c <= i and depth(n, pred, lab) == dep and all(
            pair_words(n, pred, lab, k, True)[0] == cont(k) and pair_words(n, pred, lab, k, False)[0] == proj(k)
            for k in (3, 4, 5)))
        bad += not ok
    print("random graphs that disagree with enumeration:", bad, "of 3000")
    return bad


# ---------------------------------------------------------------- the graph of a corpus

def make_graph(dump, out):
    """One vertex a constant of the corpus and of the foundation, from the rows of finder.py dump."""
    dump = pathlib.Path(dump)
    index = json.loads((dump / "INDEX.json").read_text())
    rows, units, tiers = [], 0, []
    for uid, u in sorted(index["units"].items()):
        if u["tier"] not in ("research", "foundation") or u["state"] != "ok":
            continue
        units += u["tier"] == "research"
        with open(dump / u["tier"] / u["key"] / (u["modpath"] + ".jsonl"), encoding="utf-8") as f:
            for line in f:
                r = json.loads(line)
                tiers.append(u["tier"])
                rows.append((r["name"], r["module"], r["kind"], r["own"]["kind"], r["own"].get("parent"),
                             r["type"]["c"], (r.get("value") or {}).get("c", []),
                             [c for k in r.get("ctors", []) for c in k.get("c", [])]))
    id_ = {}                                   # an equation lemma may be made in two modules: the first is taken
    for i, r in enumerate(rows):
        id_.setdefault(r[0], i)
    nodes, S, B, P = [], [], [], []
    for i, (n, m, k, own, par, t, v, c) in enumerate(rows):
        nodes.append([n, m, k, own, id_.get(par), tiers[i]])
        look = lambda xs: sorted({id_[x] for x in xs if x in id_ and x != n})
        S.append(look(t))
        proof = k == "theorem" or k == "thm"
        B.append([] if proof else look(v + c))
        P.append(look(v) if proof else [])
    kinds = collections.Counter(x[2] for x in nodes)
    pathlib.Path(out).write_text(json.dumps({"schema": "CASCADE-RETURNS-GRAPH-1", "modules": units, "nodes": nodes,
                                             "S": S, "B": B, "P": P, "build": index.get("build")}))
    print("corpus modules", units, "vertices", len(nodes), "written", sum(x[3] == "authored" for x in nodes),
          "by tier", dict(collections.Counter((x[5], x[3]) for x in nodes)), dict(kinds))
    print("edges: statements", sum(map(len, S)), "definitions", sum(map(len, B)), "proofs", sum(map(len, P)))


def layer(g, which, merge):
    """pred lists in a topological order, the vertex ids in that order, and how many vertices mutual blocks absorbed.
    merge: a generated constant is its author."""
    n = len(g["nodes"])
    top = list(range(n))
    if merge:
        for i, x in enumerate(g["nodes"]):
            j, hops = i, 0
            while g["nodes"][j][3] != "authored" and g["nodes"][j][4] is not None and hops < 20:
                j, hops = g["nodes"][j][4], hops + 1
            top[i] = j
    pred = [set() for _ in range(n)]
    for l in which:
        for v, us in enumerate(g[l]):
            for u in us:
                if top[u] != top[v]:
                    pred[top[v]].add(top[u])
    keep = sorted(set(top))
    # a mutual block is one vertex: strongly connected components, suppliers first
    comps, at = components(keep, pred), {}
    for i, c in enumerate(comps):
        for v in c:
            at[v] = i
    order = [min(c, key=lambda v: (g["nodes"][v][3] != "authored", v)) for c in comps]
    new = [sorted({at[u] for v in c for u in pred[v]} - {i}) for i, c in enumerate(comps)]
    assert all(u < i for i, us in enumerate(new) for u in us)
    return new, order, sum(len(c) - 1 for c in comps)


def labels(g, order, group, hide=None):
    """Integer labels; a constant nobody wrote is hidden."""
    code, lab = {}, []
    for v in order:
        x = g["nodes"][v]
        l = None if x[3] != "authored" or (hide and v in hide) else group(x)
        lab.append(None if l is None else code.setdefault(l, len(code)))
    return lab, code


def AREA(x):
    """The first directory in the corpus.  In the foundation the same under its planned name: Form.X is Cascade.Form.X."""
    m = x[1].split(".")
    return m[1] if m[0] in ("Cascade", "CascadeMemory") and len(m) > 1 else m[0]


GROUPS = {
    "area": AREA,
    "namespace, first part": lambda x: x[0].replace("_private.", "").split(".")[1] if x[0].replace("_private.", "").startswith("Cascade.") else x[0].split(".")[0],
    "folder": lambda x: x[1].rsplit(".", 1)[0],
}


def native(g):
    """For each constant the areas of the written types in the closure of its statement and definition bodies, as bits."""
    pred, order, _ = layer(g, "SB", False)
    code, m = {}, [0] * len(g["nodes"])
    val = [0] * len(order)
    for i, v in enumerate(order):
        x = g["nodes"][v]
        a = 0
        for u in pred[i]:
            a |= val[u]
        if x[3] == "authored" and x[2] in ("structure", "inductive", "class"):
            a |= 1 << code.setdefault(AREA(x), len(code))
        val[i] = m[v] = a
    return m, code


def hidden(g):
    """The vertices each stricter reading hides."""
    types, code = native(g)
    client = [set() for _ in g["nodes"]]
    pred, order, _ = layer(g, "SBP", True)
    for i, v in enumerate(order):
        if g["nodes"][v][3] == "authored":
            for u in pred[i]:
                if AREA(g["nodes"][order[u]]) != AREA(g["nodes"][v]):
                    client[order[u]].add(AREA(g["nodes"][v]))
    out = {"own types": set(), "own types, widely used hidden": set(), "domain-free hidden": set()}
    for v, x in enumerate(g["nodes"]):
        own = code.get(AREA(x))
        alien = own is None or not types[v] >> own & 1
        if alien:
            out["own types"].add(v)
        if alien or len(client[v]) >= 5:
            out["own types, widely used hidden"].add(v)
        if not types[v] and client[v]:
            out["domain-free hidden"].add(v)
    return out


def measure(pred, lab, words=True):
    n = len(lab)
    i, c, s, _ = returns(n, pred, lab)
    r = {"inherited": len(i), "crossing": len(c), "strict": len(s), "depth": depth(n, pred, lab)}
    if words:
        for name, cont in (("contiguous", True), ("projected", False)):
            for k in (3, 4):
                ps, top = pair_words(n, pred, lab, k, cont)
                r["AB" * (k // 2) + "A" * (k % 2) + " " + name] = len(ps)
            r["longest " + name] = top
        a, b = abca(n, pred, lab)
        r["three-label words"], r["ABCA"] = len(a), len(b)
    return r


def slices(g, order, pred, lab, code, areas):
    """Paths A → B → A of two uses, both ends written, and their distinct endpoints, for each A, B of `areas`."""
    r = {}
    for a, b in itertools.permutations(areas, 2):
        if a in code and b in code:
            x, y = code[a], code[b]
            n, ends = 0, set()
            for v, l in enumerate(lab):
                if l == x:
                    k = sum(sum(lab[w] == x for w in pred[u]) for u in pred[v] if lab[u] == y)
                    n += k
                    if k:
                        ends.add(v)
            r[f"{a}→{b}→{a}"] = [n, len(ends)]
    return r


def rewired(pred, lab, rng):
    """Exchange suppliers between consumers of one ordered pair of labels, keeping the order; ten tries an edge."""
    new = [set(p) for p in pred]
    groups = collections.defaultdict(list)
    for v, us in enumerate(pred):
        for u in us:
            if lab[u] is not None and lab[v] is not None and lab[u] != lab[v]:
                groups[lab[u], lab[v]].append([u, v])
    moved = 0
    for es in groups.values():
        for _ in range(10 * len(es)):
            e, f = rng.choice(es), rng.choice(es)
            (u, v), (x, y) = e, f
            if u != x and v != y and u < y and x < v and x not in new[v] and u not in new[y]:
                new[v].discard(u); new[v].add(x); new[y].discard(x); new[y].add(u)
                e[0], f[0] = x, u
    old = [set(p) for p in pred]
    moved = sum(len(new[v] - old[v]) for v in range(len(pred)))
    return [sorted(p) for p in new], moved, sum(map(len, groups.values()))


def count(path, seeds, out, foundation):
    g = json.loads(pathlib.Path(path).read_text())
    if not foundation:                         # nothing of the foundation uses the corpus: without labels it has no part
        for x in g["nodes"]:
            if x[5] == "foundation":
                x[3] = "foundation"
    res = {"modules": g["modules"], "vertices": len(g["nodes"]), "authored": sum(x[3] == "authored" for x in g["nodes"]),
           "edges": {l: sum(map(len, g[l])) for l in "SBP"}, "returns": {}, "controls": {}}
    hide = hidden(g)
    for merge in (False, True):
        for which in ("S", "SB", "SBP"):
            pred, order, blocks = layer(g, which, merge)
            runs = [(k, f, None) for k, f in GROUPS.items()] + [(k, AREA, h) for k, h in hide.items()]
            for name, f, h in runs:
                lab, code = labels(g, order, f, h)
                r = measure(pred, lab, words=name == "area" or h is not None)
                r["absorbed by mutual blocks"] = blocks
                if name == "area":
                    r["slices"] = slices(g, order, pred, lab, code, ("Inquiry", "Histories"))
                res["returns"][f"{name} | {which} | {'generated merged' if merge else 'generated hidden'}"] = r
                print(name, which, "merged" if merge else "raw", r, flush=True)
    pred, order, _ = layer(g, "SB", False)
    lab, _ = labels(g, order, AREA)
    mods = [g["nodes"][v][1] for v in order]
    for kind in ("rewired", "file labels", "node labels"):
        rs = []
        for seed in range(seeds):
            rng = random.Random(seed)
            if kind == "rewired":
                p, moved, cross = rewired(pred, lab, rng)
                r = measure(p, lab); r["edges moved"], r["edges between labels"] = moved, cross
            elif kind == "file labels":
                names = sorted({m for m, l in zip(mods, lab) if l is not None}); of = {m: AREA((0, m)) for m in names}
                vals = [of[m] for m in names]; rng.shuffle(vals); of = dict(zip(names, vals))
                code = {a: i for i, a in enumerate(sorted(set(vals)))}
                r = measure(pred, [None if l is None else code[of[m]] for l, m in zip(lab, mods)])
            else:
                at = [i for i, l in enumerate(lab) if l is not None]
                vals = [lab[i] for i in at]; rng.shuffle(vals)
                l2 = [None] * len(lab)
                for i, l in zip(at, vals):
                    l2[i] = l
                r = measure(pred, l2)
            rs.append(r); print(kind, seed, r, flush=True)
        res["controls"][kind] = rs
    if out:
        pathlib.Path(out).write_text(json.dumps(res, indent=1, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    if sys.argv[1:2] == ["example"]:
        sys.exit(1 if example() else 0)
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    p = sub.add_parser("graph"); p.add_argument("dump"); p.add_argument("-o", required=True)
    p = sub.add_parser("count"); p.add_argument("graph"); p.add_argument("--seeds", type=int, default=3); p.add_argument("--json")
    p.add_argument("--foundation", action="store_true", help="label the foundation's declarations too")
    a = ap.parse_args()
    if a.cmd == "graph":
        make_graph(a.dump, a.o)
    else:
        count(a.graph, a.seeds, a.json, a.foundation)
