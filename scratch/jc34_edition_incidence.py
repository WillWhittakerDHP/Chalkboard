"""The served edition's incidence against its graph and its facts.  Reads only.  Scratch for JC-3.4; not for main.

The graph the edition serves was written by the reader of its revision.  Here its incidence is projected twice: by the rule
that looks for a generated part's owner inside the part's unit (main before the cut-over), and by the rule of this checkout.
"""
import collections, hashlib, json, pathlib, sys, time

HERE = pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"
sys.path.insert(0, str(HERE))
import dependencies as D, incidence as I, families

home = D.EDITION.resolve()
out = {"edition": home.name, "seconds": {}}
t = time.time(); g = D.load("edition"); out["seconds"]["graph"] = round(time.time() - t, 2)
there = home / "incidence"
if not (there / "manifest.json").is_file():
    doc = json.loads((home / "EDITION.json").read_text())
    print(json.dumps({**out, "no_incidence": True, "revision": doc.get("revision"), "stage": (doc.get("stages") or {}).get("incidence")}, indent=1))
    raise SystemExit(0)
t = time.time(); out["check"] = I.check(there); out["seconds"]["check"] = round(time.time() - t, 2)
t = time.time(); inc = I.Incidence(there); out["seconds"]["load"] = round(time.time() - t, 2)
out["bytes"] = sum(p.stat().st_size for p in there.rglob("*") if p.is_file())
out["counts"] = inc.about["counts"]
out["complete"] = [inc.about["complete"], inc.about["why_incomplete"]]


def inside_the_unit(inc):
    """incidence.project with the owner of a part looked for in the part's own unit only."""
    tops = [i for i in range(len(inc.name)) if inc.top[i]]
    index = {i: k for k, i in enumerate(tops)}
    edges, unowned = [{} for _ in tops], collections.Counter()
    for i, refs in enumerate(inc.refs):
        me = index.get(inc.root[i])
        if me is None:
            unowned[inc.docs[inc.unit[i]]["tier"]] += 1
            continue
        own, kind = tops[me] == i, inc.kind[tops[me]]
        value = "proof" if kind == "theorem" else "body"
        parts = [("statement", refs.get("type", ())), ("statement", refs.get("constructors", ())), (value, refs.get("value", ()))]
        if not own and inc.kind[i] not in ("constructor", "recursor"):
            parts = [(value if kind not in ("structure", "inductive") else "statement", ts) for _, ts in parts]
        for layer, ts in parts:
            for x in ts:
                if isinstance(x, str):
                    continue
                j = inc.written(x)
                j = None if j is None else index[j]
                if j is not None and j != me:
                    edges[me][j] = edges[me].get(j, 0) | I.BIT[layer] * (1 if own else I.VIA)
    for es in edges:
        for j, b in es.items():
            es[j] = b & ~((b & 7) * I.VIA)
    return tops, edges, dict(unowned)


def by_name(tops, edges):
    names = [inc.name[i] for i in tops]
    at = {n: k for k, n in enumerate(names)}
    return {n: {names[j]: b for j, b in edges[k].items()} for n, k in at.items()}


def digest(pairs):
    h = hashlib.sha256()
    for n in sorted(pairs):
        h.update(json.dumps([n, sorted(pairs[n].items())]).encode())
    return h.hexdigest()[:32]


served = {n: {g.names[j]: b for j, b in g.out[i].items()} for n, i in g.at.items()}
t = time.time(); tops, edges, unowned = inside_the_unit(inc); old = by_name(tops, edges); out["seconds"]["project_inside_the_unit"] = round(time.time() - t, 2)
t = time.time(); tops2, edges2, _, unowned2 = I.project(inc); new = by_name(tops2, edges2); out["seconds"]["project_here"] = round(time.time() - t, 2)
out["served_graph"] = {"declarations": len(served), "pairs": sum(map(len, served.values())), "references": D.identity(g)["digest"]}
out["inside_the_unit"] = {"is_the_served_graph": old == served, "references": digest(old), "parts_without_an_owner": unowned,
                          "served_says": g.about["generated_parts_without_an_owner"]}
if old != served:
    out["inside_the_unit"]["names_only_one_has"] = len(set(old) ^ set(served))
    out["inside_the_unit"]["declarations_that_differ"] = sum(1 for n in set(old) & set(served) if old[n] != served[n])
a = {(n, m): b for n, es in served.items() for m, b in es.items()}
b = {(n, m): x for n, es in new.items() for m, x in es.items()}
other = {k: (a[k], b[k]) for k in a.keys() & b.keys() if a[k] != b[k]}
out["here"] = {"references": digest(new), "pairs": len(b), "new_pairs": len(b.keys() - a.keys()), "lost_pairs": len(a.keys() - b.keys()),
               "pairs_with_other_layers": len(other), "of_those_only_gain": sum(1 for x, y in other.values() if x & y == x),
               "examples": [[*k, *v] for k, v in sorted(other.items())[:5]], "new_examples": sorted(map(list, b.keys() - a.keys()))[:5],
               "parts_without_an_owner": unowned2}

# the two rules against each other on this one incidence, whatever is served: the owner of a generated part looked for in
# its own unit only (main before 31d682b), and wherever it stands
c = {(n, m): x for n, es in old.items() for m, x in es.items()}
moved = {k: (c[k], b[k]) for k in c.keys() & b.keys() if c[k] != b[k]}
out["rule_before_against_rule_now"] = {
    "pairs": [len(c), len(b)], "new_pairs": len(b.keys() - c.keys()), "lost_pairs": len(c.keys() - b.keys()),
    "pairs_with_other_layers": len(moved), "of_those_only_gain": sum(1 for x, y in moved.values() if x & y == x),
    "declarations_that_differ": len({k[0] for k in moved} | {k[0] for k in b.keys() ^ c.keys()}),
    "asked": {"Cascade.Answer.Setting.askWith -> Cascade.Answer.Out": [c.get(("Cascade.Answer.Setting.askWith", "Cascade.Answer.Out")), b.get(("Cascade.Answer.Setting.askWith", "Cascade.Answer.Out"))]},
    "bits": dict(I.BIT), "via": I.VIA,
    "gains_by_tier": dict(collections.Counter(g.tier[g.at[k[0]]] if hasattr(g, "tier") else "?" for k in moved)),
    "examples": [[*k, *v] for k, v in sorted(moved.items())[:6]], "new_examples": sorted(map(list, b.keys() - c.keys()))[:6]}

# the facts' written references against the incidence's own rows: what the declaration itself names, by its owner
F = {}
with (home / "facts" / "facts.jsonl").open(encoding="utf-8") as fh:
    for line in fh:
        r = json.loads(line)
        F.setdefault(r["name"], r)
names = [inc.name[i] for i in tops]
differ, seen, missing, examples = collections.Counter(), 0, 0, []
last = {inc.name[i]: i for i in tops}
for n, i in last.items():
    f = F.get(n)
    if f is None:
        missing += 1
        continue
    seen += 1
    refs, kind = inc.refs[i], inc.kind[i]

    def owners(ts):
        got = set()
        for x in ts:
            if not isinstance(x, str):
                w = inc.written(x)
                if w is not None and inc.name[w] != n:
                    got.add(inc.name[w])
        return got
    meaning = owners([*refs.get("type", ()), *refs.get("constructors", ()), *(refs.get("value", ()) if kind in families.DEF_KINDS else ())])
    proof = owners(refs.get("value", ())) - meaning if kind == "theorem" else set()
    for side, mine in (("statement", meaning), ("proof", proof)):
        theirs = set(f["refs"][side])
        if theirs != mine:
            differ[side] += 1
            if len(examples) < 6:
                examples.append([n, side, sorted(theirs - mine)[:3], sorted(mine - theirs)[:3]])
out["facts_written_references"] = {"declarations_compared": seen, "without_facts": missing, "differ": dict(differ), "examples_facts_only_then_incidence_only": examples}
ns = collections.Counter(x for xs in inc.spaces.values() for x in xs)
out["namespaces_named"] = {"distinct": len(ns), "most": ns.most_common(5)}
print(json.dumps(out, indent=1, ensure_ascii=False))
