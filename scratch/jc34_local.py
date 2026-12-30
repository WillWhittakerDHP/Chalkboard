"""Scratch (JC-3.4, 34-V51.2): run a scratch study from the kept typed references instead of the served edition.
usage: jc34_local.py TYPED.json SCRIPT.py [ARG ...]   (the script is run with dependencies.load reading TYPED.json)"""
import json
import pathlib
import runpy
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402

doc = json.loads(pathlib.Path(sys.argv[1]).read_text(encoding="utf-8"))
names = doc["names"]
rows = [{"kind": k, "module": m, "tier": t, "digest": None, "file": None, "line": None, "end": None, "private": False, "size": None,
         "outside": None} for k, m, t in zip(doc["kinds"], doc["modules"], doc["tiers"])]
out = [{j: b for j, b in es} for es in doc["refers_to"]]
about = {**doc["of"], "units_left_out": doc.get("units_left_out") or {}, "layers": doc.get("layers") or doc["of"].get("layers"),
         "gaps": [], "limits": []}
about.pop("digest", None)
g = D.Graph(names, rows, out, about)
if D.identity(g)["digest"] != doc["of"]["digest"]:
    raise SystemExit(f"the references in {sys.argv[1]} are not the ones it names ({g.about['digest']} here, {doc['of']['digest']} there)")
D.load = lambda where=None: g
D.TYPED = doc
sys.argv = sys.argv[2:]
runpy.run_path(sys.argv[0], run_name="__main__")
