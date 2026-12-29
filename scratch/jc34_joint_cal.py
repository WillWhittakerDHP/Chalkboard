"""Calibration of `joint` on the served edition against figures signed in JC-3.3 (issue 39, run 8176577093)."""
import itertools, json, pathlib, sys, time
HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "CascadeMemory" / "consolidation"))
import dependencies as D
g = D.from_edition(D.EDITION.resolve())
adj, users = g.view(), g.view(reverse=True)
out = {"of": D.identity(g)}
def pairs_of(name):
    i = g.find(name)
    rows = []
    for a, b in itertools.combinations(sorted(adj[i]), 2):
        if a in D.reach(adj, [b]) or b in D.reach(adj, [a]):
            continue                                    # comparable: one rests on the other
        members, least, rests = D.together(adj, users, [a, b])
        mine = set(D.reach(users, [i]))
        rows.append({"pair": [g.names[a], g.names[b]], "bits": [g.out[i][a], g.out[i][b]], "together": len(members), "carried_by_it": len(mine & members),
                     "minimal": sorted(g.names[m] for m in least)[:6], "minimal_members": len(least)})
    return sorted(rows, key=lambda r: (r["together"] - r["carried_by_it"], -r["together"]))
t = time.time()
out["Form.Pres.point_bottom"] = {"users_with_itself": len(D.reach(users, [g.find("Form.Pres.point_bottom")])), "incomparable_pairs_of_what_it_names": pairs_of("Form.Pres.point_bottom")}
q = g.find("Question.field")
mine = set(D.reach(users, [q]))
hits = []
for a, b in itertools.combinations(sorted(adj[q]), 2):
    members, least, rests = D.together(adj, users, [a, b])
    if members == mine:
        hits.append({"pair": [g.names[a], g.names[b]], "together": len(members), "alone": [len(rests[a] - members), len(rests[b] - members)],
                     "reach_without_it": [len((D.around(users, f, q) & mine) - {q}) for f in (a, b)]})
out["Question.field"] = {"users_with_itself": len(mine), "pairs_of_what_it_names_with_exactly_its_users": hits}
out["secs"] = round(time.time() - t, 1)
print(json.dumps(out, indent=1, ensure_ascii=False))
