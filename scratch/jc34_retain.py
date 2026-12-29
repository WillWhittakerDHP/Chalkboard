"""Scratch (JC-3.4, inventory #46 revision 5): before a weaker view is retired, five of the six retention tests that exact
evidence allows (the sixth, productive noise, needs investigators).  Evidence: theorems with the same canonical digest of
the statement.  Views, each a list of sets in an order:
  H  alike by membership, largest first (historical)      M  the same sets, most rested on first (membership only)
  C  same direct references, by score (corrected)          R  C's sets in seeded random orders
Exposure is counted in declarations shown.  args: LAYERS"""
import collections
import json
import pathlib
import random
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402


def main():
    layers = D.layers(sys.argv[1])
    g = D.load(str(D.EDITION.resolve()))
    n = len(g.names)
    adj = g.view(layers, False)
    par = [sorted({j for j in adj[i] if j != i}) for i in range(n)]
    S, depth, _ = D.scores(par)
    pop = [i for i in range(n) if S[i] is not None]
    anc = {}
    for i in sorted(pop, key=lambda i: depth[i]):
        a = 0
        for p in par[i]:
            a |= anc[p] | 1 << p
        anc[i] = a
    dg = {}
    for line in (D.EDITION.resolve() / "facts" / "facts.jsonl").read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        dg[r["name"]] = (r.get("digests") or {}).get("statement") if r.get("kind") == "theorem" else None
    fam = collections.defaultdict(list)
    for i in pop:
        if dg.get(g.names[i]):
            fam[dg[g.names[i]]].append(i)
    truth = {frozenset((a, b)) for ms in fam.values() for a in ms for b in ms if a < b}
    nm = lambda ms: sorted(g.names[m] for m in ms)

    def group(key):
        by = collections.defaultdict(list)
        for i in pop:
            by[key(i)].append(i)
        return [ms for ms in by.values() if len(ms) > 1]
    mem = [ms for ms in group(lambda i: anc[i]) if anc[ms[0]]]
    same = [ms for ms in group(lambda i: tuple(par[i])) if par[ms[0]]]
    views = {"H": sorted(mem, key=lambda ms: (-len(ms), nm(ms))),
             "M": sorted(mem, key=lambda ms: (-bin(anc[ms[0]]).count("1"), -len(ms), nm(ms))),
             "C": sorted(same, key=lambda ms: (-S[ms[0]], -len(ms), nm(ms)))}

    def pairs_in(ms):
        return {frozenset((a, b)) for a in ms for b in ms if a < b} & truth if len(ms) < 400 else {t for t in truth if t <= set(ms)}

    def found(order, budget):
        got, shown = set(), 0
        for ms in order:
            if shown + len(ms) > budget:
                break
            shown += len(ms)
            got |= pairs_in(ms)
        return got
    out = {"of": D.identity(g), "layers": layers, "evidence_pairs": len(truth),
           "pairs_in_one_set": {v: len(set().union(*map(pairs_in, o))) for v, o in views.items()}, "sets": {v: len(o) for v, o in views.items()}}
    # 2 early precision
    early = {}
    for v, o in views.items():
        shown = 0
        for k, ms in enumerate(o):
            shown += len(ms)
            if pairs_in(ms):
                early[v] = {"first_at_suggestion": k + 1, "declarations_shown_by_then": shown}
                break
    out["early_precision"] = early
    # 1 complementarity at equal exposure
    comp = {}
    for X in (250, 500, 1000, 3000):
        f = {v: found(o, X) for v, o in views.items()}
        rnd, r = random.Random(46), []
        for _ in range(50):
            o = views["C"][:]
            rnd.shuffle(o)
            r.append(len(found(o, X)))
        comp[str(X)] = {"H": len(f["H"]), "M": len(f["M"]), "C": len(f["C"]), "R_mean_of_50": sum(r) / 50,
                        "only_H": len(f["H"] - f["C"] - f["M"]), "only_M": len(f["M"] - f["C"] - f["H"]), "only_C": len(f["C"] - f["H"] - f["M"]),
                        "C_half_and_H_half": len(found(views["C"], X // 2) | found(views["H"], X // 2)),
                        "C_half_and_M_half": len(found(views["C"], X // 2) | found(views["M"], X // 2))}
    out["complementarity_pairs_found_within_declarations_shown"] = comp
    # 4 diagnostic disagreement
    inmem = set().union(*map(pairs_in, mem))
    insame = set().union(*map(pairs_in, same))
    out["disagreement"] = {"together_by_membership_not_by_direct_references": [nm(t) for t in sorted(inmem - insame, key=nm)][:6],
                           "count": len(inmem - insame), "together_by_neither": [nm(t) for t in sorted(truth - inmem - insame, key=nm)][:6],
                           "neither_count": len(truth - inmem - insame)}
    # 5 error tolerance: every single omission of one direct reference of one member of an evidence pair
    def anc_without(x, p):
        a = 0
        for q in par[x]:
            if q != p:
                a |= anc[q] | 1 << q
        return a
    tol = {"membership": [0, 0], "direct_references": [0, 0]}
    for t in sorted(truth, key=nm):
        a, b = sorted(t)
        for x, y in ((a, b), (b, a)):
            for p in par[x]:
                if anc[a] == anc[b]:
                    tol["membership"][1] += 1
                    tol["membership"][0] += anc_without(x, p) == anc[y]
                if par[a] == par[b]:
                    tol["direct_references"][1] += 1
    out["one_reference_omitted_still_together"] = {k: {"kept": v[0], "of": v[1]} for k, v in tol.items()}
    # the relaxation that keeps them all: direct references that differ by at most one
    near = collections.defaultdict(list)
    for i in pop:
        ps = par[i]
        for k in range(len(ps)):
            near[tuple(ps[:k] + ps[k + 1:])].append(i)
    full = collections.defaultdict(list)
    for i in pop:
        full[tuple(par[i])].append(i)
    extra_pairs = sum(len(v) * len(full.get(k, ())) for k, v in near.items()) + sum(len(v) * (len(v) - 1) // 2 for v in near.values())
    equal_pairs = sum(len(v) * (len(v) - 1) // 2 for v in full.values() if v and par[v[0]])
    out["relaxed_to_at_most_one_reference_apart"] = {"pairs_with_equal_references": equal_pairs, "further_pairs_at_most": extra_pairs}
    print(json.dumps(out))


if __name__ == "__main__":
    main()
