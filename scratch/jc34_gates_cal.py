"""dependencies.py gates on the served edition, against the figures two leads signed in JC-3.3.  Scratch; not for main."""
import contextlib, io, json, pathlib, sys, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"))
import dependencies as D

def run(*argv):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        D.main(["--from", "edition", *argv])
    return json.loads(buf.getvalue())

out = {}
t = time.time()
for goal, user in (("Cascade.Answer.Field", "Question.field"), ("Cascade.Language.Signature", "Question.field"),
                   ("Form.Pres.ups", "Form.Pres.point_bottom"), ("Form.Pres.hasChild_of_parentOf", "Form.Pres.point_bottom")):
    r = run("gates", goal, "--limit", "5")
    out[goal] = {k: r[k] for k in ("complete", "users", "with_a_gate", "gates", "gates_carrying_at_least")}
    out[goal]["top"] = [{k: x.get(k) for k in ("name", "carries", "its_gate", "uses_it_directly", "and_by_no_other_route")} for x in r["items"]]
    one = run("gates", goal, "--min", "0", "--limit", "100000")
    full = D.load("edition").find(user)
    hit = [x for x in one["items"] if x["name"].endswith(user)]
    out[goal]["the_named_user"] = [{k: x.get(k) for k in ("name", "carries", "its_gate", "uses_it_directly", "and_by_no_other_route")} for x in hit] or "not a gate: it carries nothing"
    of = run("gates", goal, "--of", "Cascade.Language.Question.verdict_noAdmissible_iff") if "Field" in goal else None
    if of:
        out[goal]["every_route_of_verdict_noAdmissible_iff_passes"] = [x["name"] for x in of.get("every_route_passes", [])] if of.get("rests_on_it") else of.get("nothing")
out["seconds"] = round(time.time() - t, 1)
# proof layer only: the same goals
r = run("gates", "Form.Pres.ups", "--layers", "proof", "--limit", "3")
out["Form.Pres.ups in proofs only"] = {"users": r["users"], "gates": r["gates"], "top": [(x["name"], x["carries"]) for x in r["items"]]}
print(json.dumps(out, indent=1, ensure_ascii=False))
