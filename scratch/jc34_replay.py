"""The verification lead's witnesses (IV/ at ecc7504) under policy.py, and one made to break the reading.  Reads the edition;
compiles into a temporary place.  Scratch for JC-3.4; not for main.

    jc34_replay.py [switches] [together] [routes] [rival]
"""
import json, pathlib, subprocess, sys, time

REPO = pathlib.Path(__file__).resolve().parent.parent
TOOL = REPO / "CascadeMemory/consolidation/policy.py"
K = "Cascade.Family.Expansion.Refinement.resolves_pair_iff_kernel"
C = "Cascade.Inquiry.Schema.Bridge.Residual.resolves_pair_iff_cells"
CELL = "Cascade.Inquiry.Schema.OutcomeCells.cell"
RIVAL = "Cascade.PriorArt.Incomplete.*"
R = "Cascade.State.Observation.Restriction."


def ask(entries, files, *policy):
    t = time.time()
    p = subprocess.run([sys.executable, "-I", "-B", str(TOOL), *entries, *[x for f in files for x in ("--file", f)], *policy], capture_output=True, text=True)
    try:
        d = json.loads(p.stdout)
    except ValueError:
        return {"exit": p.returncode, "said": (p.stdout + p.stderr)[-1500:], "seconds": round(time.time() - t, 1)}
    rows = {}
    for r in d["entries"]:
        row = {"verdict": r["verdict"]}
        if r.get("refused_by"):
            row["refused_by"] = [[b["ban"], b["by_the_entry's"], [s["constant"] for s in (b.get("route") or b["routes"][0])]] for b in r["refused_by"]]
        if (r.get("outside_the_permitted") or {}).get("count"):
            row["outside_the_permitted"] = [r["outside_the_permitted"]["count"], [[s["constant"] for s in x] for x in r["outside_the_permitted"]["nearest"][:3]]]
        for k in ("does_not_rest_on", "unknown_because"):
            if r.get(k):
                row[k] = r[k]
        if r.get("rests_on_what_is_required"):
            row["requires"] = [[x["requires"], [s["constant"] for s in x["route"]], x["route"][1]["named_in_the"]] for x in r["rests_on_what_is_required"]]
        row["rests_on"] = [r["rests_on"]["constants"], r["rests_on"]["outside_the_population"]]
        rows[r["entry"].rsplit(".", 2)[-2] + "." + r["entry"].rsplit(".", 1)[-1]] = row
    return {"seconds": round(time.time() - t, 1), "complete": d["complete"], "not_checked": len(d["not_checked"]), "entries": rows}

want = set(sys.argv[1:]) or {"switches", "together", "routes", "rival"}
out = {}
if "switches" in want:
    e = ["Cascade.State.Observation.JointRecovery.joint_iff", "Cascade.State.Observation.AdaptiveDetermination.adaptive_iff",
         "Cascade.State.Observation.PairedChecks.viaKernel", "Cascade.State.Observation.PairedChecks.viaCells", "Cascade.State.Observation.PairedChecks.two_ambiguous_readings"]
    f = ["IV/PairedChecks.lean"]
    out["deny_K"] = ask(e, f, "--ban", K)
    out["deny_C"] = ask(e, f, "--ban", C)
    out["deny_each"] = ask(e, f, "--ban", K, "--ban", C)
    out["deny_only_together"] = ask(e, f, "--ban", json.dumps({"all": [K, C]}))
if "together" in want:
    P = "Cascade.State.Observation.PairedChecks."
    e = [P + "bothRoutes", P + "viaKernel", R + "replacesViaCells", R + "replacesViaKernel"]
    f = ["IV/BothRoutes.lean", "IV/SameCriterion.lean"]
    out["only_together"] = ask(e, f, "--ban", json.dumps({"all": [K, C]}))
    out["each"] = ask(e, f, "--ban", K, "--ban", C)
    out["each_and_the_rival"] = ask(e, f, "--ban", K, "--ban", C, "--ban", RIVAL, "--permit", "Cascade.State.*", "--permit", "Cascade.Observation.*", "--permit", "Cascade.Inquiry.Schema.OutcomeCells.*")
if "routes" in want:
    e = [R + "byCells", R + "byEquality", R + "byMention"]
    f = ["IV/CellRoute.lean", "IV/EqualityRoute.lean", "scratch/witness/Mention.lean"]
    out["routes_under_the_bans"] = ask(e, f, "--ban", K, "--ban", C, "--ban", RIVAL)
    out["routes_cell_required"] = ask(e, f, "--ban", K, "--ban", C, "--ban", RIVAL, "--require", CELL)
    out["routes_cell_withdrawn"] = ask(e, f, "--ban", K, "--ban", C, "--ban", RIVAL, "--ban", CELL)
if "rival" in want:
    e = [R + "rivalInType", R + "neutral", R + "allValues_empty", R + "coincides"]
    f = ["IV/RivalType.lean", "IV/NeutralType.lean", "IV/OutsideComparison.lean"]
    out["rival_by_name"] = ask(e, f, "--ban", "Cascade.PriorArt.Incomplete.certVal")
    out["rival_by_content"] = ask(e, f, "--ban", "Cascade.PriorArt.Incomplete.certVal", "--copies")
print(json.dumps(out, indent=1, ensure_ascii=False))
