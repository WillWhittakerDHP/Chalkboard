"""incidence.py audit on real compiled mathematics: the served edition's own constants, and a witness written now.
Reads the edition; compiles the witness into a temporary place.  Scratch for JC-3.4; not for main.

    jc34_audit.py [--witness]
"""
import json, pathlib, subprocess, sys, time

REPO = pathlib.Path(__file__).resolve().parent.parent
TOOL = REPO / "CascadeMemory/consolidation/policy.py"
RIVAL = "Cascade.PriorArt.Incomplete.certVal"


def ask(*args):
    t = time.time()
    p = subprocess.run([sys.executable, "-I", "-B", str(TOOL), *args], capture_output=True, text=True)
    try:
        d = json.loads(p.stdout)
    except ValueError:
        return {"exit": p.returncode, "said": (p.stdout + p.stderr)[-1200:], "seconds": round(time.time() - t, 1)}
    brief = [{k: r.get(k) for k in ("entry", "verdict", "rests_on", "unknown_because", "outside_the_permitted", "outside_constants_not_permitted",
                                    "rests_on_the_content_of_something_banned_under_another_name", "names_something_banned_only_as_a_literal") if r.get(k) is not None}
             | {"refused_by": [{"ban": b["ban"], "by": b["by_the_entry's"], "route": [s["constant"] for s in b.get("route") or b["routes"][0]]} for b in r.get("refused_by", ())],
                "does_not_rest_on": r.get("does_not_rest_on"), "requires": [[x["requires"], [t["constant"] for t in x["route"]]] for x in r.get("rests_on_what_is_required", ())]}
             for r in d["entries"]]
    return {"seconds": round(time.time() - t, 1), "complete": d["complete"], "checked": d["checked"], "not_checked": d["not_checked"], "entries": brief}

out = {}
# what the edition holds: a statement that names the rival, the neutral notion beside it, and a user through a proof
out["edition"] = ask("Cascade.Correspondence.Incomplete.determined_iff_certVal", "Cascade.Answer.Field.Determined",
                     "Cascade.PriorArt.Incomplete.mem_certVal", "--ban", RIVAL)
out["edition_basis"] = ask("Cascade.Answer.Field.Determined", "--permit", "Cascade.Answer.*", "--outside", "Set.*")
out["no_such_ban"] = ask("Cascade.Answer.Field.Determined", "--ban", "Cascade.PriorArt.Incomplete.certValue")
if "--witness" in sys.argv:
    files = {"harmless": "Harmless", "neutral": "Neutral", "by_the_rival": "ByTheRival", "on_the_alias": "OnTheAlias", "on_the_copy": "OnTheCopy", "bypass": "Bypass"}
    names = ["Jc34Witness." + n for n in files]
    where = [x for f in files.values() for x in ("--file", f"scratch/witness/{f}.lean")]
    out["witness"] = ask(*names, *where, "--ban", RIVAL)
    out["witness_copies"] = ask("Jc34Witness.on_the_copy", "--file", "scratch/witness/OnTheCopy.lean", "--ban", RIVAL, "--copies")
    out["witness_basis"] = ask(*names, *where, "--ban", RIVAL, "--require", "Cascade.Answer.Field.Determined", "--permit", "Cascade.Answer.*", "--permit", "Jc34Witness.*")
    out["witness_joint"] = ask(*names, *where, "--ban", json.dumps({"all": [RIVAL, "Cascade.Answer.Field.Determined"]}))
print(json.dumps(out, indent=1, ensure_ascii=False))
