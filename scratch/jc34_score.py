"""Scratch (JC-3.4, inventory #46): size the prime dependency reading on the served edition before it is written into
dependencies.py.  Read-only.  S(x) by the parent recurrence, the forward count of every route from x, and what a cycle
leaves undefined.  Prints aggregates only."""
import collections
import hashlib
import json
import pathlib
import sys
import time

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402
import families  # noqa: E402


def main():
    budget = float(sys.argv[1]) if len(sys.argv) > 1 else 120.0
    g = D.load(str(D.EDITION.resolve()))
    n = len(g.names)
    print(json.dumps({"of": D.identity(g), "population": n}))
    for layers, direct in ((["statement", "body", "proof"], False), (["statement", "body", "proof"], True), (["statement"], False),
                           (["statement", "body"], False)):
        t = time.time()
        adj = g.view(layers, direct)
        selfs = sum(1 for i in range(n) if i in adj[i])
        par = [sorted(set(adj[i]) - {i}) for i in range(n)]
        comps = families.sccs(n, par)
        big = [c for c in comps if len(c) > 1]
        S, depth = [None] * n, [None] * n
        for c in comps:
            if len(c) > 1:
                continue
            i = c[0]
            if any(S[j] is None for j in par[i]):
                continue
            S[i] = sum(1 + S[j] for j in par[i])
            depth[i] = 1 + max(depth[j] for j in par[i]) if par[i] else 0
        defined = [s for s in S if s is not None]
        bits, pos, at = D.ancestry(par)
        entries = sum(b.bit_count() for b in bits)
        head = {"layers": layers, "direct_only": direct, "edges": sum(map(len, par)), "self_references": selfs,
                "sets_that_refer_to_each_other": len(big), "in_them": sum(map(len, big)), "largest_set": max(map(len, big), default=0),
                "defined": len(defined), "not_defined": n - len(defined), "roots": sum(1 for s in defined if s == 0),
                "largest_score_digits": len(str(max(defined))), "sum_of_scores_digits": len(str(sum(defined))),
                "deepest": max(d for d in depth if d is not None), "strict_row_entries": entries,
                "median_score": sorted(defined)[len(defined) // 2], "secs_recurrence": round(time.time() - t, 1)}
        t, done, same, rows, h = time.time(), 0, 0, 0, hashlib.sha256()
        order = sorted(range(n), key=lambda i: hashlib.sha256(g.names[i].encode()).digest())      # no favoured corner
        for i in order:
            if time.time() - t > budget:
                break
            e, unknown = D.route_counts(par, i)
            done += 1
            if S[i] is None:
                same += bool(unknown) or i in {x for c in big for x in c}
                continue
            rows += len(e)
            same += not unknown and sum(e.values()) == S[i]
        secs = time.time() - t
        print(json.dumps({**head, "forward_counted": done, "agree": same, "row_entries_counted": rows, "secs_forward": round(secs, 1),
                          "secs_for_all_at_this_rate": round(secs * n / max(done, 1))}))


if __name__ == "__main__":
    main()
