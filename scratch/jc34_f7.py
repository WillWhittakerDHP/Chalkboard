"""Scratch (JC-3.4, inventory #46 F7): alternatives and simultaneous requirements, kept as families of witnesses.
A requirement is a statement; a witness for it is what one of its proofs rests on (strict ancestry, every plane).
Alternatives: the theorems with the same canonical statement digest.  A family of witnesses is kept as its minimal
members; two requirements together are met by the unions of one witness of each, minimized after the union.
args: DIGEST-KEY (as jc34_pair.py truth; `statement`)"""
import collections
import itertools
import json
import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402


def minimal(ws):
    """The members of a family that hold no other member; equal members once."""
    ws = sorted(set(ws), key=lambda w: bin(w).count("1"))
    keep = []
    for w in ws:
        if not any(k & w == k for k in keep):
            keep.append(w)
    return keep


def together(a, b):
    return minimal(x | y for x in a for y in b)


def main():
    # the stated case, on four letters: (A or B) and (B or C) is met by B, and by A with C
    A, B, C = 1, 2, 4
    assert together([A, B], [B, C]) == [B, A | C]
    assert minimal([]) == [] and minimal([0]) == [0] and together([], [0]) == [] and together([0], [A]) == [A]
    key = sys.argv[1]
    g = D.load(str(D.EDITION.resolve()))
    n = len(g.names)
    adj = g.view(list(D.LAYERS), False)
    par = [[j for j in adj[i] if j != i] for i in range(n)]
    S, depth, sets = D.scores(par)
    bits, pos, at = D.ancestry(adj)
    size = lambda w: bin(w).count("1")
    dg = {}
    for line in (D.EDITION.resolve() / "facts" / "facts.jsonl").read_text(encoding="utf-8").splitlines():
        r = json.loads(line)
        d = r.get("digests")
        i = g.at.get(r["name"])
        if i is not None and isinstance(d, dict) and d.get(key) and g.rows[i]["kind"] == "theorem":
            dg[i] = d[key]
    fam = collections.defaultdict(list)
    for i, d in dg.items():
        fam[d].append(i)
    fam = sorted((sorted(ms, key=lambda m: g.names[m]) for ms in fam.values() if len(ms) > 1), key=lambda ms: g.names[ms[0]])
    print(json.dumps({"of": D.identity(g), "requirements_with_alternatives": len(fam), "witnesses": sum(map(len, fam)),
                      "the_stated_case": "(A or B) and (B or C): B, and A with C"}))
    out = collections.Counter()
    rows = []
    for ms in fam:
        ws = [bits[m] & ~(1 << pos[m]) for m in ms]
        mn = minimal(ws)
        common = ws[0]
        for w in ws[1:]:
            common &= w
        least_support = min(ms, key=lambda m: (size(bits[m]), g.names[m]))
        scored = [m for m in ms if S[m] is not None]
        least_score = min(scored, key=lambda m: (S[m], g.names[m])) if scored else None
        out["families"] += 1
        out["one witness holds every other (pruning loses nothing but the larger proofs)"] += len(mn) == 1
        out["incomparable witnesses kept"] += len(mn) > 1
        out["a witness that rests on nothing (the empty sufficient support)"] += any(w == 0 for w in ws)
        out["no one withdrawal defeats every witness (nothing is common to all)"] += common == 0
        out["least score is not least support"] += least_score is not None and size(bits[least_score]) != size(bits[least_support])
        out["a witness without a score"] += len(scored) < len(ms)
        rows.append({"requirement": g.names[ms[0]], "witnesses": len(ms), "minimal": len(mn), "sizes": sorted(size(w) for w in ws),
                     "common_to_all": size(common), "least_support": g.names[least_support],
                     "least_score": g.names[least_score] if least_score is not None else None})
    print(json.dumps({"alternatives": dict(out)}))
    for r in rows:
        print(json.dumps(r))
    # two requirements together: every pair of families
    joint = collections.Counter()
    saved = []
    for (ia, a), (ib, b) in itertools.combinations(enumerate(fam), 2):
        wa = minimal(bits[m] & ~(1 << pos[m]) for m in a)
        wb = minimal(bits[m] & ~(1 << pos[m]) for m in b)
        tog = together(wa, wb)
        joint["pairs of requirements"] += 1
        joint["unions before minimizing"] += len(wa) * len(wb)
        joint["minimal joint supports"] += len(tog)
        joint["pairs where minimizing after the union drops one"] += len(tog) < len(wa) * len(wb)
        best = min(tog, key=size)
        apart = min(map(size, wa)) + min(map(size, wb))
        joint["pairs where the least joint support is not the two least supports united"] += size(best) < size(min(wa, key=size) | min(wb, key=size))
        saved.append(apart - size(best))
        # withdrawals: one declaration that defeats every joint support, or none
        common = tog[0]
        for w in tog[1:]:
            common &= w
        joint["pairs no single withdrawal defeats"] += common == 0
    saved.sort()
    print(json.dumps({"together": dict(joint), "shared_between_the_two_least_supports": {
        "least": saved[0], "median": saved[len(saved) // 2], "most": saved[-1]} if saved else None}))


if __name__ == "__main__":
    main()
