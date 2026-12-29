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


import re
import policy as P

PRIVATE = re.compile(r"^_private\.[\w.]+?\.0\.")
norm = lambda x: PRIVATE.sub("_private.0.", x)                     # an entry file is compiled under its own module name
both = I.over(top, P.under(None, top.about.get("foundation")))    # what the files name outside themselves, found in the edition
out["joined_complete"] = [both.about["complete"], both.about["why_incomplete"], sorted(both.twice)[:5]]


def said(inc, i):
    """One constant as names: its kind, whether generated, what it belongs to, and what it names in each role."""
    w = inc.written(i)
    return (inc.kind[i], inc.generated[i], None if w is None else norm(inc.name[w]),
            tuple((role, tuple(sorted(norm(t if isinstance(t, str) else inc.name[t]) for t in ts))) for role, ts in sorted(inc.refs[i].items())))

there = {}
for i, x in enumerate(ed.name):
    there.setdefault(norm(x), []).append(i)
same = differ = missing = several = 0
examples, by_module = [], {}
for i in range(len(top.name)):
    got = there.get(norm(top.name[i]), [])
    row = by_module.setdefault(top.docs[top.unit[i]]["module"], [0, 0, 0])
    if len(got) > 1:                              # Lean realizes f.eq_1 wherever f is first unfolded: take the one of this module
        mine = [x for x in got if ed.docs[ed.unit[x]]["module"] == top.docs[top.unit[i]]["module"] and ed.name[x] == top.name[i]]
        got = mine if len(mine) == 1 else got
    if len(got) != 1:
        missing += not got
        several += len(got) > 1
        row[2] += 1
        if len(examples) < 8:
            examples.append({"constant": top.name[i], "in_the_edition": len(got)})
        continue
    a, b = said(both, i), said(ed, got[0])
    same += a == b
    differ += a != b
    row[a != b] += 1
    if a != b and len(examples) < 8:
        examples.append({"constant": top.name[i], "clean": a, "edition": b})
out["constants"] = {"the_same": same, "differ": differ, "not_in_the_edition": missing, "several_in_the_edition": several}
out["modules_with_a_difference"] = {m: r for m, r in by_module.items() if r[1] or r[2]}
out["modules_compared"] = len(by_module)
out["examples"] = examples
name = "Cascade.State.Present.JointSets.tight_union"
hits = [i for n, ids in ed.at.items() if n.endswith("tight_union") for i in ids]
users = sorted({ed.name[ed.written(i)] for i, rs in enumerate(ed.refs) for ts in rs.values() for t in ts if t in hits and ed.written(i) is not None and ed.written(i) not in hits})
out["tight_union_in_the_edition"] = {"constants": sorted({ed.name[i] for i in hits}), "used_by": users}
out["seconds"] = round(time.time() - t0, 1)
print(json.dumps(out, indent=1, ensure_ascii=False, default=str))
