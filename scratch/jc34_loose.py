"""Scratch (JC-3.4, inventory #46 revision 3, open item of 34-E32): the paired control of jc34_pair.py scored by looser
evidence than equal statements: the families of the consolidation index, class by class.  A pair is two members of one
family.  Arms: sets of declarations that rest on the same declarations (membership), and groups with the same direct
references; orders as in jc34_pair.py.  args: LAYERS [half=SEED:0|1] [CLASS ...] (default: every class with at least
five families; with half=, only the families whose members all lie in that seeded half of the subject directories)"""
import collections
import glob
import json
import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402


def main():
    layers = D.layers(sys.argv[1])
    g = D.load(str(D.EDITION.resolve()))
    n = len(g.names)
    adj = g.view(layers, False)
    par = [[j for j in adj[i] if j != i] for i in range(n)]
    S, depth, sets = D.scores(par)
    bits, pos, at = D.ancestry(adj)
    by = collections.defaultdict(list)
    for i in range(n):
        by[bits[i]].append(i)
    old = [ms for b, ms in by.items() if b and len(ms) > 1]
    direct = collections.defaultdict(list)
    for ms in old:
        for m in ms:
            direct[(bits[m], tuple(par[m]))].append(m)
    new = [ms for ms in direct.values() if len(ms) > 1]
    nm = lambda ms: sorted(g.names[m] for m in ms)
    reach = lambda ms: bin(bits[ms[0]]).count("1")
    score = lambda ms: -1 if S[ms[0]] is None else S[ms[0]]
    arms = (("H membership, largest first", sorted(old, key=lambda ms: (-len(ms), nm(ms)))),
            ("M membership, most rested on first", sorted(old, key=lambda ms: (-reach(ms), -len(ms), nm(ms)))),
            ("C same direct references, by score", sorted(new, key=lambda ms: (-score(ms), -len(ms), nm(ms)))))
    F = {}
    for f in sorted(glob.glob(str(REPO / "CascadeMemory" / "consolidation" / "index" / "families.*.json"))):
        F.update(json.loads(pathlib.Path(f).read_text(encoding="utf-8")))
    meta = json.loads((REPO / "CascadeMemory" / "consolidation" / "index" / "META.json").read_text(encoding="utf-8"))
    classes = collections.Counter(v["class"] for v in F.values())
    half = None
    if len(sys.argv) > 2 and sys.argv[2].startswith("half="):      # half=SEED:0 or half=SEED:1, a seeded half of the subjects
        import random
        seed, which = sys.argv[2][5:].split(":")
        subject = lambda i: ".".join((g.rows[i]["module"] or "?").split(".")[:2])
        subjects = sorted({subject(i) for i in range(n)})
        random.Random(seed).shuffle(subjects)
        mine = set(subjects[int(which)::2])
        half = {i for i in range(n) if subject(i) in mine}
        del sys.argv[2]
    want = sys.argv[2:] or sorted(c for c, k in classes.items() if k >= 5)
    print(json.dumps({"of": D.identity(g), "layers": layers, "index_generated_at": meta.get("generated_at"), "families_in_the_index": len(F),
                      "sets_by_membership": len(old), "groups_by_direct_references": len(new),
                      "evidence_within_a_half_of_the_subjects": None if half is None else len(half)}))
    for cls in want:
        fams, absent = [], 0
        for v in F.values():
            if v["class"] != cls:
                continue
            ms = sorted({g.at[x] for x in v.get("names") or [] if x in g.at})
            absent += len(set(v.get("names") or [])) - len(ms)
            if len(ms) > 1 and (half is None or all(m in half for m in ms)):
                fams.append(ms)
        of = {m: k for k, ms in enumerate(fams) for m in ms}
        pairs = sum(len(ms) * (len(ms) - 1) // 2 for ms in fams)
        row = {"class": cls, "families_in_the_index": classes[cls], "with_two_or_more_members_here": len(fams),
               "members_not_in_this_edition": absent, "pairs": pairs}
        for arm, sets_ in arms:
            found, first, shown, cand, at100, at1000, budget = 0, None, 0, 0, 0, 0, {}
            for k, ms in enumerate(sets_):
                c = collections.Counter(of[m] for m in ms if m in of)
                hit = sum(x * (x - 1) // 2 for x in c.values())
                shown += len(ms)
                cand += len(ms) * (len(ms) - 1) // 2
                if hit and first is None:
                    first = {"suggestion": k + 1, "declarations_shown_by_then": shown, "candidate_pairs_by_then": cand,
                             "size_of_that_set": len(ms)}
                found += hit
                at100 += bool(hit) and k < 100
                at1000 += bool(hit) and k < 1000
                for lim in (1000, 10000, 100000):               # true pairs reached within a budget of candidate pairs
                    if cand <= lim:
                        budget[str(lim)] = found
            row[arm] = {"pairs_in_one_set": found, "first": first, "sets_holding_one_among_the_first_100": at100, "among_the_first_1000": at1000,
                        "true_pairs_within_candidate_pairs": {str(lim): budget.get(str(lim), 0) for lim in (1000, 10000, 100000)},
                        "candidate_pairs_in_all": cand}
        print(json.dumps(row))


if __name__ == "__main__":
    main()
