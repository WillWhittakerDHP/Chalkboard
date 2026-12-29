"""incidence.py audit on real compiled mathematics: the served edition's own constants, and a witness written now.
Reads the edition; compiles the witness into a temporary place.  Scratch for JC-3.4; not for main.

    jc34_audit.py [--witness]
"""
import json, pathlib, subprocess, sys, time

REPO = pathlib.Path(__file__).resolve().parent.parent
TOOL = REPO / "CascadeMemory/consolidation/incidence.py"
RIVAL = "Cascade.PriorArt.Incomplete.certVal"


def ask(*args):
    t = time.time()
    p = subprocess.run([sys.executable, "-I", "-B", str(TOOL), "audit", *args], capture_output=True, text=True)
    try:
        d = json.loads(p.stdout)
    except ValueError:
        return {"exit": p.returncode, "said": (p.stdout + p.stderr)[-1200:], "seconds": round(time.time() - t, 1)}
    brief = [{k: r.get(k) for k in ("entry", "verdict", "rests_on", "unknown_because", "outside_the_permitted", "outside_constants_not_permitted",
                                    "rests_on_the_content_of_something_banned_under_another_name", "names_something_banned_only_as_a_literal") if r.get(k) is not None}
             | {"refused_by": [{"ban": b["ban"], "by": b["by_the_entry's"], "route": [s["constant"] for s in b.get("route") or b["routes"][0]]} for b in r.get("refused_by", ())],
                "does_not_rest_on": r.get("does_not_rest_on")}
             for r in d["entries"]]
    return {"seconds": round(time.time() - t, 1), "complete": d["complete"], "checked": d["checked"], "not_checked": d["not_checked"], "entries": brief}

out = {}
# what the edition holds: a statement that names the rival, the neutral notion beside it, and a user through a proof
out["edition"] = ask("Cascade.Correspondence.Incomplete.determined_iff_certVal", "Cascade.Answer.Field.Determined",
                     "Cascade.PriorArt.Incomplete.mem_certVal", "--ban", RIVAL)
out["edition_basis"] = ask("Cascade.Answer.Field.Determined", "--permit", "Cascade.Answer.*", "--outside", "Set.*")
out["no_such_ban"] = ask("Cascade.Answer.Field.Determined", "--ban", "Cascade.PriorArt.Incomplete.certValue")
if "--witness" in sys.argv:
    rel = "scratch/Jc34Witness.lean"
    (REPO / rel).write_text('''import Cascade.Correspondence.Incomplete

namespace Jc34Witness
open Cascade.PriorArt.Incomplete

variable {M A : Type}

/-- Proved by `rfl`, and its statement names the rival. -/
theorem harmless (Γ : Set M) (q : M → A) : certVal Γ q = certVal Γ q := rfl

/-- The same thought with the rival out of the statement and out of the proof. -/
theorem neutral (Γ : Set M) (q : M → A) (a : A) (h : Cascade.Answer.Field.Determined Γ q a) : Cascade.Answer.Field.Determined Γ q a := h

/-- The statement is neutral; the proof goes through the rival. -/
theorem by_the_rival [Nontrivial A] (Γ : Set M) (q : M → A) (a : A) (h : Cascade.Answer.Field.Determined Γ q a) :
    Cascade.Answer.Field.Determined Γ q a :=
  (Cascade.Correspondence.Incomplete.determined_iff_certVal Γ q a).mpr ((Cascade.Correspondence.Incomplete.determined_iff_certVal Γ q a).mp h)

/-- The rival under another name. -/
def alias (Γ : Set M) (q : M → A) : Set A := certVal Γ q

/-- The rival written out again. -/
def again (Γ : Set M) (q : M → A) : Set A := certInter Γ (fun m => {q m})

theorem on_the_alias (Γ : Set M) (q : M → A) : alias Γ q = alias Γ q := rfl
theorem on_the_copy (Γ : Set M) (q : M → A) : again Γ q = again Γ q := rfl

end Jc34Witness
''')
    names = ["Jc34Witness." + n for n in ("harmless", "neutral", "by_the_rival", "on_the_alias", "on_the_copy")]
    out["witness"] = ask(*names, "--file", rel, "--ban", RIVAL)
    out["witness_copies"] = ask("Jc34Witness.on_the_copy", "--file", rel, "--ban", RIVAL, "--copies")
    out["witness_basis"] = ask(*names, "--file", rel, "--ban", RIVAL, "--require", "Cascade.Answer.Field.Determined", "--permit", "Cascade.Answer.*", "--permit", "Jc34Witness.*")
    out["witness_joint"] = ask(*names, "--file", rel, "--ban", json.dumps({"all": [RIVAL, "Cascade.Answer.Field.Determined"]}))
    (REPO / rel).unlink()
print(json.dumps(out, indent=1, ensure_ascii=False))
