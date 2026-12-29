"""Scratch (JC-3.4, inventory #46): register rows not yet exercised, each as an exact check on one edition.
  p2 LAYERS   recover direct parents from the complete rows alone; is "the same exact row" the same as "the same direct
              parents"?; what one of two equal statements rests on that the other does not; cost beside bitmaps
  s2 LAYERS   the number F itself: its logarithm under the rule's primes, under small primes in name order, and under
              small primes in shuffled orders (seeded): what survives relabelling
  a1 LAYERS   digits at one prime: the low digits (residues) of the exponent against its size, as partitions of what
              rests on a declaration, compared with the written subjects and a shuffle
  q3 LAYERS   seeded adaptive sampling against uniform, greedy and deterministic orders, on the exact evidence of equal
              statements; budget and seeds declared"""
import collections
import json
import math
import pathlib
import random
import sys
import time

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402


def entropy(counts, m):
    return -sum(c / m * math.log2(c / m) for c in counts if c)


def ranks(v):
    o = sorted(range(len(v)), key=v.__getitem__)
    r = [0.0] * len(v)
    i = 0
    while i < len(o):
        j = i
        while j + 1 < len(o) and v[o[j + 1]] == v[o[i]]:
            j += 1
        for k in range(i, j + 1):
            r[o[k]] = (i + j) / 2
        i = j + 1
    return r


def spearman(a, b):
    ra, rb = ranks(a), ranks(b)
    ma, mb = sum(ra) / len(ra), sum(rb) / len(rb)
    num = sum((x - ma) * (y - mb) for x, y in zip(ra, rb))
    return num / math.sqrt(sum((x - ma) ** 2 for x in ra) * sum((y - mb) ** 2 for y in rb))


def main():
    mode, layers = sys.argv[1], D.layers(sys.argv[2])
    g = D.load(str(D.EDITION.resolve()))
    n = len(g.names)
    adj = g.view(layers, False)
    par = [sorted({j for j in adj[i] if j != i}) for i in range(n)]
    t0 = time.time()
    S, depth, _ = D.scores(par)
    t_scores = time.time() - t0
    t0 = time.time()
    rows = {i: D.route_counts(par, i)[0] for i in range(n) if S[i] is not None}
    t_rows = time.time() - t0
    pop = sorted(rows)
    head = {"of": D.identity(g), "layers": layers, "declarations_with_a_row": len(pop)}

    def subject(i):
        parts = (g.rows[i]["module"] or "?").split(".")
        return parts[1] if parts[0] == "CascadeMemory" and len(parts) > 1 else ".".join(parts[:2])

    def digests():
        dg = {}
        for line in (D.EDITION.resolve() / "facts" / "facts.jsonl").read_text(encoding="utf-8").splitlines():
            r = json.loads(line)
            i = g.at.get(r["name"]) if hasattr(g, "at") and isinstance(g.at, dict) else None
            dg[r["name"]] = (r.get("digests") or {}).get("statement")
        return dg

    if mode == "p2":
        ok = bad = 0
        for x in pop:
            found = []
            for a in sorted((a for a in rows[x] if a != x), key=lambda a: -depth[a]):
                if rows[x][a] - sum(rows[b].get(a, 0) for b in found) == 1:
                    found.append(a)
                elif rows[x][a] - sum(rows[b].get(a, 0) for b in found) != 0:
                    bad += 1
            ok += sorted(found) == par[x]
        by_row, by_par = collections.defaultdict(list), collections.defaultdict(list)
        for x in pop:
            by_row[frozenset((a, k) for a, k in rows[x].items() if a != x)].append(x)
            by_par[tuple(par[x])].append(x)
        same = sorted(map(tuple, by_row.values())) == sorted(map(tuple, by_par.values()))
        t0 = time.time()
        bits, _, _ = D.ancestry(adj)
        t_bits = time.time() - t0
        dg = digests()
        fam = collections.defaultdict(list)
        for x in pop:
            if g.rows[x]["kind"] == "theorem" and dg.get(g.names[x]):
                fam[dg[g.names[x]]].append(x)
        apart = []
        for ms in fam.values():
            for i in range(len(ms)):
                for j in range(i + 1, len(ms)):
                    a, b = ms[i], ms[j]
                    if par[a] != par[b]:
                        only = lambda u, v: sorted(g.names[k] for k in rows[u] if k != u and k not in rows[v])[:6]
                        common = sum(min(rows[a][k], rows[b].get(k, 0)) for k in rows[a] if k != a)
                        apart.append({"a": g.names[a], "b": g.names[b], "score_a": S[a], "score_b": S[b], "common_part_sum": common,
                                      "only_a_rests_on": only(a, b), "only_b_rests_on": only(b, a)})
        print(json.dumps({**head, "direct_parents_recovered_from_rows_alone": ok, "of": len(pop), "residues_other_than_0_or_1": bad,
                          "groups_with_the_same_exact_row": sum(1 for v in by_row.values() if len(v) > 1),
                          "groups_with_the_same_direct_parents": sum(1 for v in by_par.values() if len(v) > 1),
                          "the_two_partitions_are_the_same": same,
                          "seconds": {"scores_only": round(t_scores, 2), "all_rows": round(t_rows, 2), "membership_bitmaps": round(t_bits, 2)},
                          "sizes": {"row_entries": sum(map(len, rows.values())), "direct_references": sum(len(par[x]) for x in pop),
                                    "bitmap_bits_set": sum(bin(bits[x]).count("1") for x in pop)},
                          "equal_statements_with_different_direct_parents": len(apart), "they_are": apart[:6]}))
    elif mode == "s2":
        order = sorted(range(n), key=lambda i: g.names[i])
        small = []
        k = 2
        while len(small) < n:
            if all(k % q for q in small if q * q <= k):
                small.append(k)
            k += 1
        logp1 = {i: math.log(D.prime_of(g.names[i])) for i in range(n)}
        f = lambda lp: [sum(k * lp[a] for a, k in rows[x].items()) for x in pop]
        base = f(logp1)
        inname = f({i: math.log(small[r]) for r, i in enumerate(order)})
        score = [S[x] + 1 for x in pop]
        out = {**head, "largest_small_prime": small[-1],
               "rank_agreement_with_score_plus_one": {"rule_primes": round(spearman(base, score), 6), "small_primes_in_name_order": round(spearman(inname, score), 6)}}
        rnd, agree, withscore = random.Random(46), [], []
        for _ in range(5):
            o = order[:]
            rnd.shuffle(o)
            sh = f({i: math.log(small[r]) for r, i in enumerate(o)})
            agree.append(round(spearman(sh, inname), 6))
            withscore.append(round(spearman(sh, score), 6))
        out["small_primes_shuffled_against_name_order"] = agree
        out["small_primes_shuffled_against_score"] = withscore
        top = lambda v: {g.names[pop[i]] for i in sorted(range(len(pop)), key=lambda i: -v[i])[:100]}
        out["of_the_100_greatest_by_score_also_greatest_by"] = {"rule_primes": len(top(score) & top(base)), "small_primes_in_name_order": len(top(score) & top(inname))}
        print(json.dumps(out))
    elif mode == "a1":
        reach = collections.Counter(a for x in pop for a in rows[x] if a != x)
        print(json.dumps(head))
        for a, _ in reach.most_common(4):
            cell = [x for x in pop if a in rows[x] and x != a]
            subj = [subject(x) for x in cell]
            m = len(cell)
            hs = entropy(list(collections.Counter(subj).values()), m)

            def shared(lab, labels):
                return entropy(list(collections.Counter(lab).values()), m) + hs - entropy(list(collections.Counter(zip(lab, labels)).values()), m)
            res = {}
            for nm, fn in (("exponent mod 2", lambda k: k % 2), ("mod 4", lambda k: k % 4), ("mod 8", lambda k: k % 8), ("mod 16", lambda k: k % 16),
                           ("size, in 2 classes", lambda k: min(k.bit_length(), 24) * 2 // 25), ("size, in 4", lambda k: min(k.bit_length(), 24) * 4 // 25),
                           ("size, in 8", lambda k: min(k.bit_length(), 24) * 8 // 25), ("size, every doubling", lambda k: k.bit_length())):
                lab = [fn(rows[x][a]) for x in cell]
                rnd, null = random.Random(46), []
                for _ in range(10):
                    s2 = subj[:]
                    rnd.shuffle(s2)
                    null.append(shared(lab, s2))
                res[nm] = {"cells": len(set(lab)), "shared_bits": round(shared(lab, subj), 3), "above_shuffled": round(shared(lab, subj) - sum(null) / 10, 3)}
            print(json.dumps({"at_the_prime_of": g.names[a], "rest_on_it": m, "subjects_among_them": len(set(subj)), "subject_bits": round(hs, 3), "digits": res}))
    elif mode == "q3":
        dg = digests()
        by_par = collections.defaultdict(list)
        for x in pop:
            by_par[tuple(par[x])].append(x)
        groups = sorted((ms for ms in by_par.values() if len(ms) > 1), key=lambda ms: (-S[ms[0]], -len(ms), sorted(g.names[m] for m in ms)))

        def hit(ms):
            c = collections.Counter(dg.get(g.names[m]) for m in ms if g.rows[m]["kind"] == "theorem" and dg.get(g.names[m]))
            return any(k > 1 for k in c.values())
        H = [hit(ms) for ms in groups]
        N, B, SEEDS, K = len(groups), 300, 400, 10
        strata = {"score": [min(K - 1, r * K // N) for r in range(N)]}
        bysize = sorted(range(N), key=lambda i: (-len(groups[i]), i))
        st = [0] * N
        for r, i in enumerate(bysize):
            st[i] = min(K - 1, r * K // N)
        strata["size"] = st
        res = {"deterministic, by score": sum(H[:B]), "deterministic, largest first": sum(H[i] for i in bysize[:B]),
               "deterministic, least score first": sum(H[::-1][:B])}

        def adaptive(st, rnd, floor):
            left = collections.defaultdict(list)
            for i in range(N):
                left[st[i]].append(i)
            for v in left.values():
                rnd.shuffle(v)
            a, b, got, outside = collections.Counter(), collections.Counter(), 0, 0
            for _ in range(B):
                live = [s for s in left if left[s]]
                if rnd.random() < floor:
                    s = rnd.choice(live)
                    outside += 1
                else:
                    s = max(live, key=lambda s: rnd.betavariate(1 + a[s], 1 + b[s]))
                i = left[s].pop()
                a[s] += H[i]
                b[s] += not H[i]
                got += H[i]
            return got
        for nm, fn in (("uniform", lambda rnd: sum(H[i] for i in rnd.sample(range(N), B))),
                       ("adaptive on strata of score, a tenth kept for exploring", lambda rnd: adaptive(strata["score"], rnd, 0.1)),
                       ("adaptive on strata of size, a tenth kept for exploring", lambda rnd: adaptive(strata["size"], rnd, 0.1)),
                       ("adaptive on strata of score, nothing kept", lambda rnd: adaptive(strata["score"], rnd, 0.0))):
            got = [fn(random.Random(4600 + s)) for s in range(SEEDS)]
            res[nm] = {"mean": round(sum(got) / SEEDS, 2), "least": min(got), "most": max(got), "none_found_in": sum(1 for x in got if x == 0)}
        print(json.dumps({**head, "groups": N, "holding_equal_statements": sum(H), "budget_of_openings": B, "seeds": SEEDS, "strata": K,
                          "by_stratum_of_score": [sum(H[i] for i in range(N) if strata["score"][i] == s) for s in range(K)], "found": res}))


if __name__ == "__main__":
    main()
