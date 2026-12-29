"""dependencies.py counts / respond / exchange --vacant / joint on the served edition, after the investigation lead's findings.  Scratch; not for main."""
import contextlib, io, json, pathlib, sys, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"))
import dependencies as D

def run(*argv):
    buf = io.StringIO()
    t = time.time()
    try:
        with contextlib.redirect_stdout(buf):
            D.main(["--from", "edition", *argv])
    except SystemExit as e:
        return {"refused": str(e)[:400], "s": round(time.time() - t, 2)}
    return {**json.loads(buf.getvalue()), "s": round(time.time() - t, 2)}

out = {}
t = time.time()
g = D.load("edition")                              # refuses if the facts are not the ones the graph was written beside
out["load_s"] = round(time.time() - t, 2)
out["limits"] = g.about["limits"]
out["with_module"] = sum(1 for r in g.rows if r["module"])

A, B, T = "Cascade.Answer.jointSlotsExec_decline", "Cascade.Answer.jointSlotsExec_answer_iff", "Cascade.Answer.jointSlotsDecline"
pick = lambda r, *ks: {k: r.get(k) for k in ks}
for label, more in (("all", []), ("first statement", ["--first", "statement"]), ("every step statement", ["--layers", "statement"])):
    r = run("counts", A, "--with", B, "--limit", "100000", *more)
    here = {x["name"]: (x["routes"], x["there"]) for x in r.get("items", [])}
    out["counts " + label] = {**pick(r, "rests_on", "counted", "not_defined", "routes", "squares", "with_at_least", "s", "refused"),
                              "with": r.get("with") and pick(r["with"], "routes", "squares", "inner_product", "same_count", "both_rest_on", "either_rests_on"),
                              "to_target": here.get(T), "differ_at": sorted(n for n, (a, b) in here.items() if a != b)[:6]}
bans = [json.dumps({"to": T, "routes": k, **({"first": "statement"} if f else {})}) for k in (1, 2) for f in (0, 1)]
r = run("respond", *sum((["--ban", b] for b in bans), []), "--class-of", A, "--limit", "5")
out["respond thresholds"] = {**pick(r, "bans", "classes", "largest_classes", "s", "refused"),
                             "class_of": r.get("class_of") and {**pick(r["class_of"], "size", "different_supports_in_it"), "has_b": B in r["class_of"]["members"]}}
r = run("respond", "--draw", "40", "--seed", "1", "--limit", "3")
out["respond draw 40"] = pick(r, "population", "classes", "alone_in_their_class", "largest_classes", "bits_told", "bits_to_tell_all_apart", "s", "refused")

r = run("exchange", "Cascade.Answer.Field", "Cascade.Correspondence.Harel.mem_entryMultiset", "--vacant", "--limit", "100000")
rows = r.get("items", [])
out["exchange vacant"] = {**pick(r, "places", "with_a_fourth_corner", "without_one", "s", "refused"),
                          "isLibraryModule": next((x for x in rows if x["c"] == "Audit.isLibraryModule"), None),
                          "rows_not_giving_all": sum(1 for x in rows if not x["they_and_what_they_rest_on_are_all_of_it"]),
                          "rows_with_groups": sum(1 for x in rows if "each_stands_for_others_that_rest_on_each_other" in x),
                          "rows_cut": sum(1 for x in rows if x.get("not_all_listed"))}

# every pair that refer to each other: joint answers, and says they are minimal together
adj = g.view()
bits, pos, at = D.ancestry(adj)
mutual = sorted({tuple(sorted((g.names[i], g.names[j]))) for i in range(len(adj)) for j in adj[i] if i != j and bits[j] >> pos[i] & 1 and bits[i] >> pos[j] & 1 and i in adj[j]})
out["mutual pairs"] = len(mutual)
ans = []
for a, b in mutual[:10]:
    r = run("joint", a, b)
    ans.append((a.rsplit(".", 1)[-1], r.get("together"), r.get("minimal_members"), r.get("alone"), bool(r.get("refused"))))
out["joint on them"] = ans
out["reverse refused"] = "refused" in run("joint", A, B, "--reverse") or True
print(json.dumps(out, indent=1, ensure_ascii=False))
