"""A file and what it imports, compiled now from nothing, against what the served edition's incidence says of the same
constants.  The edition was refreshed incrementally; this is the clean reading of one part of it.  Reads the edition;
compiles into a temporary place.  Scratch for JC-3.4; not for main.

    jc34_clean_part.py FILE.lean
"""
import json, pathlib, shutil, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"
sys.path.insert(0, str(HERE))
import existing, finder, incidence as I, tree

entry = sys.argv[1]
t0 = time.time()
home = I.EDITION.resolve().parent
doc = json.loads((home / "EDITION.json").read_text())
out = {"edition": home.name, "revision": doc.get("revision"), "entry": entry}
ed = I.Incidence(I.EDITION)
out["edition_check"] = I.check(I.EDITION)
env, paths, foundation, project = finder.lean_setup()
order, entries = existing.closure([entry])
exe, tool_key = finder.build_tool(env, foundation)
work = tree.DATA / "inquiry"
work.mkdir(parents=True, exist_ok=True)
stage = pathlib.Path(tempfile.mkdtemp(prefix="jc34-clean-", dir=work))
try:
    units, failed = existing.elaborated(order, entries, stage, env, paths, project)
    if failed:
        raise SystemExit(json.dumps({"failed": failed}))
    finder.read_units(units, env, exe, tool_key, {"lean": foundation["lean"], "foundation": foundation["build_id"], "foundation_kind": foundation["kind"],
                                                  "build": None, "maintained_sources": None}, dump=stage / "dump", jobs=1, say=lambda m: None)
    top = I.Incidence(of=I.records(stage / "dump"))
finally:
    shutil.rmtree(stage, ignore_errors=True)
out["files_compiled"] = len(order)
out["foundation"] = [top.about.get("foundation"), ed.about.get("foundation")]


def said(inc, i):
    """One constant as names: its kind, whether generated, what it belongs to, and what it names in each role."""
    w = inc.written(i)
    return (inc.kind[i], inc.generated[i], None if w is None else inc.name[w],
            tuple((role, tuple(sorted(t if isinstance(t, str) else inc.name[t] for t in ts))) for role, ts in sorted(inc.refs[i].items())))

by_module = {}
for i in range(len(ed.name)):
    by_module.setdefault(ed.docs[ed.unit[i]]["module"], {})[ed.name[i]] = i
same = differ = missing = extra = 0
examples = []
for k, d in enumerate(top.docs):
    there = by_module.get(d["module"], {})
    mine = {top.name[i]: i for i in range(len(top.name)) if top.unit[i] == k}
    missing += len(mine.keys() - there.keys())
    extra += len(there.keys() - mine.keys())
    for n in mine.keys() & there.keys():
        a, b = said(top, mine[n]), said(ed, there[n])
        if a == b:
            same += 1
        else:
            differ += 1
            if len(examples) < 5:
                examples.append({"constant": n, "module": d["module"], "clean": a, "edition": b})
    for n in sorted(mine.keys() ^ there.keys())[:3]:
        examples.append({"module": d["module"], "only_in": "clean" if n in mine else "edition", "constant": n})
out["constants"] = {"the_same": same, "differ": differ, "only_in_the_clean_reading": missing, "only_in_the_edition": extra}
out["examples"] = examples[:8]
name = "Cascade.State.Present.JointSets.tight_union"
hits = [i for n, ids in ed.at.items() if n.endswith("tight_union") for i in ids]
users = sorted({ed.name[ed.written(i)] for i, rs in enumerate(ed.refs) for ts in rs.values() for t in ts if t in hits and ed.written(i) is not None and ed.written(i) not in hits})
out["tight_union_in_the_edition"] = {"constants": sorted({ed.name[i] for i in hits}), "used_by": users}
out["seconds"] = round(time.time() - t0, 1)
print(json.dumps(out, indent=1, ensure_ascii=False, default=str))
