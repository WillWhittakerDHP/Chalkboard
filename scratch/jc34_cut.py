"""Scratch (JC-3.4, inventory #46 revision 4): can the index propose an organization of the corpus from neutral entry?
One rule on both indexes: at each cell choose the declaration whose induced partition of the cell has the most entropy,
divide, and go on; stop at a cell of at most MIN members, at DEPTH, or where no declaration divides it.
  old arm        a declaration divides a cell into those that rest on it and those that do not (membership).
  corrected arm  it divides the cell by how many routes lead to it: 0, 1, 2, 3-4, 5-8, ... (the valuation at its prime).
Compared with the hierarchy people wrote (the subject directory of each declaration's module) only afterwards.
args: LAYERS [DEPTH] [MIN]"""
import collections
import json
import math
import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402


def entropy(counts, m):
    return -sum(c / m * math.log2(c / m) for c in counts if c)


def main():
    layers = D.layers(sys.argv[1])
    DEPTH = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    MIN = int(sys.argv[3]) if len(sys.argv) > 3 else 40
    g = D.load(str(D.EDITION.resolve()))
    n = len(g.names)
    adj = g.view(layers, False)
    par = [[j for j in adj[i] if j != i] for i in range(n)]
    S, depth, _ = D.scores(par)
    rows = {}
    for i in range(n):
        if S[i] is not None:
            rows[i] = D.route_counts(par, i)[0]
    pop = sorted(rows)
    reach, routes, most = collections.Counter(), collections.Counter(), collections.Counter()
    for i in pop:
        for a, k in rows[i].items():
            reach[a] += 1
            routes[a] += k
            most[a] = max(most[a], k)

    def subject(i):
        parts = (g.rows[i]["module"] or "?").split(".")
        return parts[1] if parts[0] == "CascadeMemory" and len(parts) > 1 else ".".join(parts[:2])
    subj = {i: subject(i) for i in pop}
    hubs = sorted(routes, key=lambda a: (-(routes[a] - reach[a]), g.names[a]))[:8]
    print(json.dumps({"of": D.identity(g), "layers": layers, "depth": DEPTH, "least_cell": MIN, "declarations_with_a_row": len(pop),
                      "without": n - len(pop), "subjects": len(set(subj.values())),
                      "largest_subjects": collections.Counter(subj.values()).most_common(6),
                      "most_reconvergence": [{"name": g.names[a], "rests_on_it": reach[a], "routes_to_it": routes[a], "largest": most[a],
                                              "subject": subject(a)} for a in hubs],
                      "most_rested_on": [{"name": g.names[a], "rests_on_it": reach[a], "routes_to_it": routes[a]}
                                         for a in sorted(reach, key=lambda a: (-reach[a], g.names[a]))[:5]]}))

    cls = {"old": lambda k: 1, "corrected": lambda k: k.bit_length() if k < 3 else (k - 1).bit_length() + 1}
    for arm in ("old", "corrected"):
        leaves, first, why = [], None, collections.Counter()

        def divide(cell, d):
            nonlocal first
            if len(cell) <= MIN or d == DEPTH:
                leaves.append(cell)
                why["small" if len(cell) <= MIN else "depth"] += 1
                return
            tally = collections.defaultdict(collections.Counter)
            for i in cell:
                for a, k in rows[i].items():
                    tally[a][cls[arm](k)] += 1
            best, at = 0.0, None
            for a, c in tally.items():
                h = entropy(list(c.values()) + [len(cell) - sum(c.values())], len(cell))
                if h > best + 1e-12 or (abs(h - best) <= 1e-12 and at is not None and g.names[a] < g.names[at]):
                    best, at = h, a
            if at is None or best < 1e-9:
                leaves.append(cell)
                why["nothing divides it"] += 1
                return
            parts = collections.defaultdict(list)
            for i in cell:
                parts[cls[arm](rows[i][at]) if at in rows[i] else 0].append(i)
            if d == 0:
                first = {"by": g.names[at], "subject": subject(at), "entropy_bits": round(best, 3),
                         "cells": {str(c): {"size": len(ms), "subjects": collections.Counter(subj[i] for i in ms).most_common(3)}
                                   for c, ms in sorted(parts.items())}}
            for c, ms in sorted(parts.items()):
                divide(ms, d + 1)
        divide(pop, 0)
        m = len(pop)
        joint = collections.Counter((k, subj[i]) for k, cell in enumerate(leaves) for i in cell)
        hl = entropy([len(c) for c in leaves], m)
        hs = entropy(list(collections.Counter(subj.values()).values()), m)
        mi = hl + hs - entropy(list(joint.values()), m)
        pure = [c for c in leaves if collections.Counter(subj[i] for i in c).most_common(1)[0][1] >= 0.9 * len(c)]
        sizes = sorted(map(len, leaves))
        print(json.dumps({"arm": arm, "first_cut": first, "leaves": len(leaves), "stopped": dict(why), "largest_leaf": sizes[-1],
                          "median_leaf": sizes[len(sizes) // 2], "information_shared_with_the_written_subjects_bits": round(mi, 3),
                          "of_subject_bits": round(hs, 3), "normalized": round(2 * mi / (hl + hs), 3),
                          "leaves_nine_tenths_one_subject": len(pure), "declarations_in_them": sum(map(len, pure))}))


if __name__ == "__main__":
    main()
