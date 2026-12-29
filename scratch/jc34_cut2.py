"""Scratch (JC-3.4, inventory #46 revision 4, second round).  The three questions crossed, on one edition, one rule.
Rule (as jc34_cut.py): in each cell choose the feature whose partition of the cell has the most entropy; divide; stop at MIN
members or where nothing divides.  Arms differ only in the information given:
  up-set      what a declaration rests on, as membership                 (the historical index)
  up-count    the same, with the number of routes (valuation classes)    (the corrected index)
  down-set    what rests on a declaration, as membership                 (transposed, plain)
  down-count  the same with the number of routes
  both-set    up-set and down-set together
  both-count  up-count and down-count together
  nearest     plain method, no search: the deepest declaration it rests on that at least MIN declarations rest on
Each is compared with the subject directories people wrote, and with the same leaves after the subjects are shuffled
(seeded), so that an arm with more leaves is not credited for their number.
args: LAYERS [MIN] [SHUFFLES]"""
import collections
import json
import math
import pathlib
import random
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402


def entropy(counts, m):
    return -sum(c / m * math.log2(c / m) for c in counts if c)


def klass(k):
    return k.bit_length() if k < 3 else (k - 1).bit_length() + 1


def main():
    layers = D.layers(sys.argv[1])
    MIN = int(sys.argv[2]) if len(sys.argv) > 2 else 40
    SHUFFLES = int(sys.argv[3]) if len(sys.argv) > 3 else 5
    g = D.load(str(D.EDITION.resolve()))
    n = len(g.names)
    adj = g.view(layers, False)
    par = [[j for j in adj[i] if j != i] for i in range(n)]
    S, depth, _ = D.scores(par)
    up = {i: {a: k for a, k in D.route_counts(par, i)[0].items() if a != i} for i in range(n) if S[i] is not None}
    pop = sorted(up)
    down = {i: {} for i in pop}
    for i in pop:
        for a, k in up[i].items():
            if a in down:
                down[a][i] = k
    reach = {a: len(down[a]) for a in pop}

    def subject(i):
        parts = (g.rows[i]["module"] or "?").split(".")
        return parts[1] if parts[0] == "CascadeMemory" and len(parts) > 1 else ".".join(parts[:2])
    subj = {i: subject(i) for i in pop}
    m = len(pop)
    hs = entropy(list(collections.Counter(subj.values()).values()), m)

    def shared(leaves, labels):
        joint = collections.Counter((k, labels[i]) for k, cell in enumerate(leaves) for i in cell)
        return entropy([len(c) for c in leaves], m) + hs - entropy(list(joint.values()), m)

    def report(arm, leaves, extra):
        mi = shared(leaves, subj)
        rnd, null = random.Random(46), []
        for _ in range(SHUFFLES):
            vals = [subj[i] for i in pop]
            rnd.shuffle(vals)
            null.append(shared(leaves, dict(zip(pop, vals))))
        base = sum(null) / len(null)
        sizes = sorted(map(len, leaves))
        pure = [c for c in leaves if len(c) > 1 and collections.Counter(subj[i] for i in c).most_common(1)[0][1] >= 0.9 * len(c)]
        print(json.dumps({"arm": arm, "leaves": len(leaves), "largest_leaf": sizes[-1], "median_leaf": sizes[len(sizes) // 2],
                          "alone": sum(1 for s in sizes if s == 1), "shared_with_subjects_bits": round(mi, 3),
                          "after_shuffling_subjects_bits": round(base, 3), "above_shuffled_bits": round(mi - base, 3),
                          "of_what_is_left_to_explain": round((mi - base) / (hs - base), 3) if hs > base else None,
                          "leaves_of_two_or_more_nine_tenths_one_subject": len(pure), "declarations_in_them": sum(map(len, pure)),
                          **extra}))

    print(json.dumps({"of": D.identity(g), "layers": layers, "least_cell": MIN, "shuffles": SHUFFLES, "seed": 46, "declarations": m,
                      "subjects": len(set(subj.values())), "subject_bits": round(hs, 3)}))

    feats = {"up-set": lambda i: ((("u", a), 1) for a in up[i]),
             "up-count": lambda i: ((("u", a), klass(k)) for a, k in up[i].items()),
             "down-set": lambda i: ((("d", a), 1) for a in down[i]),
             "down-count": lambda i: ((("d", a), klass(k)) for a, k in down[i].items())}
    feats["both-set"] = lambda i: (*feats["up-set"](i), *feats["down-set"](i))
    feats["both-count"] = lambda i: (*feats["up-count"](i), *feats["down-count"](i))
    sys.setrecursionlimit(100000)
    for arm, feat in feats.items():
        leaves, why, firsts = [], collections.Counter(), []

        def divide(cell, d):
            if len(cell) <= MIN:
                leaves.append(cell)
                why["small"] += 1
                return
            tally = collections.defaultdict(collections.Counter)
            for i in cell:
                for a, c in feat(i):
                    tally[a][c] += 1
            best, at = 0.0, None
            for a, c in tally.items():
                h = entropy(list(c.values()) + [len(cell) - sum(c.values())], len(cell))
                if h > best + 1e-12 or (at is not None and abs(h - best) <= 1e-12 and (a[0], g.names[a[1]]) < (at[0], g.names[at[1]])):
                    best, at = h, a
            if at is None or best < 1e-9:
                leaves.append(cell)
                why["nothing divides it"] += 1
                return
            parts = collections.defaultdict(list)
            for i in cell:
                parts[dict(feat(i)).get(at, 0)].append(i)
            if d < 3 and len(firsts) < 4:
                firsts.append({"depth": d, "of": len(cell), "by": ("rests on " if at[0] == "u" else "is rested on by ") + g.names[at[1]],
                               "cells": sorted(map(len, parts.values()), reverse=True)[:6]})
            for c, ms in sorted(parts.items()):
                divide(ms, d + 1)
        divide(pop, 0)
        report(arm, leaves, {"stopped": dict(why), "first_cuts": firsts})

    near = collections.defaultdict(list)
    for i in pop:
        c = [a for a in up[i] if reach[a] >= MIN]
        near[max(c, key=lambda a: (depth[a], g.names[a])) if c else None].append(i)
    report("nearest", list(near.values()), {"with_none": len(near[None])})

    # the converse: unusual distributions.  Among the 40 most rested on, pairs never rested on together.
    hubs = sorted(pop, key=lambda a: (-reach[a], g.names[a]))[:40]
    never, always = [], []
    for x in range(len(hubs)):
        for y in range(x + 1, len(hubs)):
            a, b = hubs[x], hubs[y]
            if a in up[b] or b in up[a]:
                continue
            both = len(down[a].keys() & down[b].keys())
            if both == 0:
                never.append((g.names[a], reach[a], g.names[b], reach[b]))
            elif both >= 0.95 * min(reach[a], reach[b]):
                always.append((g.names[a], reach[a], g.names[b], reach[b], both))
    per = sorted(((sum(down[a].values()) / reach[a], g.names[a], reach[a]) for a in pop if reach[a] >= 200), reverse=True)
    print(json.dumps({"among_the_40_most_rested_on": {"pairs_neither_resting_on_the_other_never_rested_on_together": len(never),
                                                     "examples": never[:6], "nearly_always_together": len(always),
                                                     "examples_together": always[:6]},
                      "routes_per_declaration_resting_on_it_at_least_200": {"highest": [(round(r), nm, k) for r, nm, k in per[:6]],
                                                                         "lowest": [(round(r, 2), nm, k) for r, nm, k in per[-4:]],
                                                                         "exactly_one_route_each": sum(1 for r, _, _ in per if r == 1.0),
                                                                         "of": len(per)}}))


if __name__ == "__main__":
    main()
