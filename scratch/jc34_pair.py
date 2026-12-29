"""Scratch (JC-3.4, inventory #46 revision 3): one disclosure rule over the `alike` sets, on the index as it was
(membership) and as corrected (exact rows).  Rule, fixed before any row was opened:
  old arm       every set of declarations that rest on the same declarations, largest first, then by name; no stop but the end.
  corrected arm the groups whose members have the same exact row, by score (most inherited first), then size, then name;
                a member whose row is its own is not shown; a set whose routes are not defined is shown last, as unknown.
args: PLANE-LAYERS [name or module substrings of cases already opened ...]"""
import collections
import json
import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402


def main():
    layers = D.layers(sys.argv[1])
    probes = sys.argv[2:]
    g = D.load(str(D.EDITION.resolve()))
    n = len(g.names)
    adj = g.view(layers, False)
    par = [[j for j in adj[i] if j != i] for i in range(n)]
    S, depth, sets = D.scores(par)
    bits, pos, at = D.ancestry(adj)
    by = collections.defaultdict(list)
    for i in range(n):
        by[bits[i]].append(i)
    old = sorted((ms for b, ms in by.items() if b and len(ms) > 1), key=lambda ms: (-len(ms), sorted(g.names[m] for m in ms)))
    new, unknown, alone = [], [], 0
    for ms in old:
        rows = collections.defaultdict(list)
        for m in ms:
            e, u = D.route_counts(par, m)
            rows[None if u else frozenset(e.items())].append(m)
        if None in rows:
            unknown.append(ms)
            continue
        for grp in rows.values():
            if len(grp) > 1:
                new.append(grp)
            else:
                alone += 1
    new.sort(key=lambda ms: (-S[ms[0]], -len(ms), sorted(g.names[m] for m in ms)))
    name = lambda ms: sorted(g.names[m] for m in ms)
    first = next((k for k, (a, b) in enumerate(zip(old, new)) if name(a) != name(b)), None)
    print(json.dumps({"of": D.identity(g), "layers": layers, "old_arm_sets": len(old), "old_arm_declarations": sum(map(len, old)),
                      "corrected_arm_groups": len(new), "corrected_arm_declarations": sum(map(len, new)),
                      "not_shown_a_row_of_their_own": alone, "shown_as_unknown_sets": len(unknown),
                      "unknown_declarations": sum(map(len, unknown)), "first_position_the_arms_differ": first,
                      "old_first": {"size": len(old[0]), "score": S[old[0][0]]}, "corrected_first": {"size": len(new[0]), "score": S[new[0][0]]},
                      "corrected_scores_at_positions": {str(k): S[new[k][0]] for k in (0, 9, 99, 999, len(new) - 1) if k < len(new)}}))
    if probes and probes[0] == "say":                         # what the members of the first corrected groups state
        F = {}
        for line in (D.EDITION.resolve() / "facts" / "facts.jsonl").read_text(encoding="utf-8").splitlines():
            r = json.loads(line)
            F[r["name"]] = r
        print(json.dumps({"facts_keys": sorted(next(iter(F.values())))}))
        for i, ms in enumerate(new[int(probes[1]):int(probes[2])], int(probes[1])):
            for x in name(ms):
                r = F.get(x, {})
                text = next((r[k] for k in ("statement", "type", "signature", "says") if isinstance(r.get(k), str)), "")
                print(json.dumps({"position": i, "name": x, "states": " ".join(text.split())[:420]}))
        return
    if probes and probes[0] == "truth":                       # both arms against evidence neither used: equal statements
        import random
        F = {}
        for line in (D.EDITION.resolve() / "facts" / "facts.jsonl").read_text(encoding="utf-8").splitlines():
            r = json.loads(line)
            F[r["name"]] = r
        sample = next(iter(F.values()))["digests"]
        key = probes[1] if len(probes) > 1 else None
        if key is None:
            print(json.dumps({"digests_of_one_row": sample if not isinstance(sample, dict) else {k: str(v)[:40] for k, v in sample.items()}}))
            return
        dg = {}
        for i in range(n):
            d = F.get(g.names[i], {}).get("digests")
            if isinstance(d, dict) and d.get(key) and g.rows[i]["kind"] == "theorem":
                dg[i] = d[key]
        fam = collections.defaultdict(list)
        for i, d in dg.items():
            fam[d].append(i)
        fam = [ms for ms in fam.values() if len(ms) > 1]
        pair_total = sum(len(ms) * (len(ms) - 1) // 2 for ms in fam)
        print(json.dumps({"evidence": "theorems with the same canonical digest of the " + key, "theorems_with_a_digest": len(dg),
                          "families": len(fam), "theorems_in_them": sum(map(len, fam)), "pairs": pair_total}))

        def found(ms):
            c = collections.Counter(dg[m] for m in ms if m in dg)
            return sum(k * (k - 1) // 2 for k in c.values())
        reachof = lambda ms: bin(bits[ms[0]]).count("1")
        nm = lambda ms: sorted(g.names[m] for m in ms)
        known = [ms for ms in old if S[ms[0]] is not None]
        arms = (("old sets, largest first (historical)", old),
                ("old sets, by how many declarations they rest on (membership only)", sorted(old, key=lambda ms: (-reachof(ms), -len(ms), nm(ms)))),
                ("old sets, by score", sorted(known, key=lambda ms: (-S[ms[0]], -len(ms), nm(ms)))),
                ("exact-row groups, by how many declarations they rest on", sorted(new, key=lambda ms: (-reachof(ms), -len(ms), nm(ms)))),
                ("exact-row groups, by score (corrected)", new),
                ("exact-row groups, smallest score first", new[::-1]))
        for arm, sets_ in arms:
            hits = [found(ms) for ms in sets_]
            run = lambda order: {str(k): sum(1 for h in order[:k] if h) for k in (10, 100, 1000, len(order))}
            rnd, shuf = random.Random(46), []
            for _ in range(20):
                o = hits[:]
                rnd.shuffle(o)
                shuf.append(sum(1 for h in o[:100] if h))
            first = next((k for k, h in enumerate(hits) if h), None)
            shown = [sum(len(ms) for ms in sets_[:k]) for k in (10, 100, 1000)]
            print(json.dumps({"arm": arm, "sets": len(sets_), "pairs_found_in_one_set": sum(hits), "of_pairs": pair_total,
                              "sets_holding_one": sum(1 for h in hits if h), "first_at_position": first,
                              "sets_holding_one_among_the_first": run(hits), "declarations_shown_by_the_first_10_100_1000": shown,
                              "same_sets_in_random_order_first_100_mean_of_20": sum(shuf) / 20}))
        return
    if probes and probes[0] == "across":                      # rule 2, chosen after rule 1 was read: the same row in different modules
        k = int(probes[1])
        mods = lambda ms: {g.rows[m]["module"] for m in ms}
        tier = lambda ms: sorted({str(g.rows[m]["tier"]) for m in ms})
        for arm, sets_ in (("old", old), ("corrected", new)):
            wide = [ms for ms in sets_ if len(mods(ms)) > 1]
            print(json.dumps({"arm": arm, "in_more_than_one_module": len(wide), "declarations": sum(map(len, wide)),
                              "by_tiers": dict(collections.Counter("+".join(tier(ms)) for ms in wide)),
                              "theorems_only": sum(1 for ms in wide if {g.rows[m]["kind"] for m in ms} == {"theorem"})}))
            for i, ms in enumerate(wide[:k]):
                print(json.dumps({"arm": arm, "position": i, "size": len(ms), "score": S[ms[0]], "tiers": tier(ms),
                                  "kinds": sorted({g.rows[m]["kind"] for m in ms}), "modules": sorted(mods(ms))[:3], "members": name(ms)[:4]}))
        return
    if probes and probes[0] == "open":                        # the first of each arm, as each would show them
        k = int(probes[1])
        show = lambda ms: {"size": len(ms), "score": S[ms[0]], "depth": depth[ms[0]], "kinds": sorted({g.rows[m]["kind"] for m in ms}),
                           "modules": sorted({g.rows[m]["module"] for m in ms})[:3], "members": name(ms)[:5]}
        for arm, sets_ in (("old", old), ("corrected", new)):
            for i, ms in enumerate(sets_[:k]):
                print(json.dumps({"arm": arm, "position": i, **show(ms)}))
        return
    where_old = {m: k for k, ms in enumerate(old) for m in ms}
    where_new = {m: k for k, ms in enumerate(new) for m in ms}
    lost = {m for ms in unknown for m in ms}
    for p in probes:
        hit = [i for i in range(n) if p in g.names[i] or p in (g.rows[i]["module"] or "")]
        inside = [i for i in hit if i in where_old]
        seen = {}
        for i in inside:
            seen.setdefault(where_old[i], []).append(i)
        print(json.dumps({"probe": p, "declarations": len(hit), "in_an_old_set": len(inside), "old_sets": len(seen),
                          "cases": [{"old_position": k, "old_set_size": len(old[k]), "of_the_probe": len(ms),
                                     "corrected_positions": sorted({where_new[m] for m in old[k] if m in where_new}),
                                     "not_shown": sum(1 for m in old[k] if m not in where_new and m not in lost),
                                     "unknown": sum(1 for m in old[k] if m in lost), "score": S[old[k][0]],
                                     "members": name(old[k])[:6]} for k, ms in sorted(seen.items())[:8]]}))


if __name__ == "__main__":
    main()
