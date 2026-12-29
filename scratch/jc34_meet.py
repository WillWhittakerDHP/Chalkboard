"""Where the places a question reaches by words and a region found by structure meet, on the served edition.  Reads only.
Scratch for JC-3.4; not for main."""
import json, pathlib, sys
home = pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"
sys.path.insert(0, str(home))
import dependencies as D

g = D.load("edition")
out = {"references": D.identity(g)["digest"], "declarations": len(g.names)}
REGION = ["Cascade.MinimalFailure.HellyWitness", "Cascade.MinimalFailure.separated_helly"]
WORDS = ["Cascade.Balance.Meter.field_continued_eq_iff", "Cascade.Balance.Meter.exists_longer_history",
         "Cascade.State.Present.Stages.Continuation.Consistent", "Cascade.Choice.Transversal.Compactness.exists_finite_sufficient_iff_ultrafilter",
         "Cascade.Histories.Records.stage₁"]
if sys.argv[1:] == ["answer"]:                  # what the question's answer turned out to be, in the corpus's own words
    WORDS = ["Cascade.MinimalFailure.finite_fail_of_isClosed", "Cascade.MinimalFailure.finite_failure_of_isClosed",
             "Cascade.MinimalFailure.iocC_no_finite_witness", "Cascade.MinimalFailure.SetPFits"]
adj = g.view(D.layers("statement,body,proof"), False)
rev = g.view(D.layers("statement,body,proof"), False, reverse=True)


def closure(adj, i):
    seen, todo = {i}, [i]
    while todo:
        for j in adj[todo.pop()]:
            if j not in seen:
                seen.add(j); todo.append(j)
    return seen

ids = {n: g.find(n) for n in REGION + WORDS}
down = {n: closure(adj, i) for n, i in ids.items()}
up = {n: closure(rev, i) for n, i in ids.items()}
top = lambda s, k=6: sorted((g.names[i] for i in s), key=lambda n: (-len(rev[g.find(n)]), n))[:k]
rows = []
for w in WORDS:
    for r in REGION:
        below, above = down[w] & down[r], up[w] & up[r]
        rows.append({"words": w, "region": r, "one_rests_on_the_other": ids[r] in down[w] or ids[w] in down[r],
                     "both_rest_on": len(below), "the_most_used_of_those": top(below, 4), "used_together_by": len(above), "such_as": sorted(g.names[i] for i in above)[:4]})
out["pairs"] = rows
out["rests_on"] = {n: len(s) - 1 for n, s in down.items()}
out["used_by"] = {n: len(s) - 1 for n, s in up.items()}
print(json.dumps(out, indent=1, ensure_ascii=False))
