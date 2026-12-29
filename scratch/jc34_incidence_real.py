"""incidence.py on real Lean rows, and a disposable declaration appended to one file: the build that reads only what changed
against a build from nothing.  A file of the corpus and the corpus files it imports are compiled into a temporary place and
dumped with the corpus's own reader; nothing in the checkout or the corpus is written.  Scratch for JC-3.4; not for main.

    jc34_incidence_real.py ENTRY.lean [--edit FILE.lean]
"""
import json, os, pathlib, shutil, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"
sys.path.insert(0, str(HERE))
import dependencies as D, existing, finder, incidence as I, tree

entry = sys.argv[1]
edit = sys.argv[sys.argv.index("--edit") + 1] if "--edit" in sys.argv else None
t0 = time.time()
env, paths, foundation, project = finder.lean_setup()
order, entries = existing.closure([entry])
exe, tool_key = finder.build_tool(env, foundation)
work = tree.DATA / "inquiry"
work.mkdir(parents=True, exist_ok=True)
stage = pathlib.Path(tempfile.mkdtemp(prefix="jc34-", dir=work))
out = {"entry": entry, "files": [rel for _, rel in order], "seconds": {"tool": round(time.time() - t0, 1)}}
META = {"lean": foundation["lean"], "foundation": foundation["build_id"], "foundation_kind": foundation["kind"], "build": None, "maintained_sources": None}


def compile_all(extra=None):
    """Compile every file in import order (as existing.py file does); `extra`: {rel: text appended}."""
    env["LEAN_PATH"] = os.pathsep.join([str(stage / "olean"), *paths])
    units = []
    for name, rel in order:
        mod = pathlib.PurePosixPath(*tree.name_parts(name)).as_posix()
        src = stage / "src" / (mod + ".lean")
        src.parent.mkdir(parents=True, exist_ok=True)
        text = (tree.REPO / rel).read_text(encoding="utf-8") + ((extra or {}).get(rel) or "")
        olean = stage / "olean" / (mod + ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        if not (src.is_file() and src.read_text(encoding="utf-8") == text and olean.is_file()) or extra:
            src.write_text(text, encoding="utf-8")
            p = subprocess.run(["lean", "--json", f"--root={stage / 'src'}", "-o", str(olean), str(src)], env=env, capture_output=True, text=True, cwd=project)
            if p.returncode or not olean.is_file():
                raise SystemExit(json.dumps({"failed": rel, "said": (p.stdout + p.stderr)[-1500:]}))
        units.append({"id": "inquiry:" + mod, "tier": "research", "modpath": mod, "module": name, "olean": str(olean), "file": rel, "state": "ok"})
    return units


def read(units):
    said = []
    finder.read_units(units, env, exe, tool_key, dict(META), dump=stage / "dump", jobs=1, say=said.append)
    return said


def tree_of(d):
    return {p.relative_to(d).as_posix(): p.read_bytes() for p in sorted(d.rglob("*")) if p.is_file()}


def compare(tag):
    g = D.read_dump(stage / "dump")
    inc = I.Incidence(stage / tag)
    tops, edges, outside, unowned = I.project(inc)
    same = [inc.name[i] for i in tops] == g.names and edges == g.out and outside == [r["outside"] for r in g.rows] and unowned == g.about["generated_parts_without_an_owner"]
    cross = sum(1 for i in range(len(inc.name)) if not inc.top[i] and inc.root[i] == i and inc.written(i) is not None)
    return {"the_projection_is_dependencies_py_reading": same, "constants": len(inc.name), "written": len(tops), "generated": sum(inc.generated),
            "pairs": sum(map(len, edges)), "pairs_through_generated_parts_only": sum(1 for es in edges for b in es.values() if not b & 7),
            "parts_without_an_owner_in_their_unit": sum(unowned.values()), "of_those_with_a_written_owner_in_another_unit": cross,
            "counts": inc.about["counts"], "check": I.check(stage / tag)}, inc

try:
    t = time.time()
    units = compile_all()
    out["seconds"]["compile"] = round(time.time() - t, 1)
    t = time.time()
    out["dump"] = read(units)[:1]
    out["seconds"]["dump"] = round(time.time() - t, 1)
    t = time.time()
    out["first_build"] = I.build(stage / "dump", stage / "a", stage / "kept", log=lambda *_: None)
    out["seconds"]["incidence"] = round(time.time() - t, 2)
    out["first"], inc = compare("a")
    out["again"] = I.build(stage / "dump", stage / "a2", stage / "kept", log=lambda *_: None)["read_anew"]
    out["again_is_the_same_files"] = tree_of(stage / "a2") == tree_of(stage / "a")
    # one generated part and one written declaration, as the incidence has them
    some = next((i for i in range(len(inc.name)) if inc.generated[i] and inc.refs[i].get("value")), None)
    if some is not None:
        out["a_generated_part"] = {"name": inc.name[some], "belongs_to": inc.name[inc.written(some)] if inc.written(some) is not None else None,
                                   "names": {r: len(ts) for r, ts in inc.refs[some].items()},
                                   "outside": sorted(t for ts in inc.refs[some].values() for t in ts if isinstance(t, str))[:6]}
    if edit:
        # a disposable declaration, appended to one file of the closure: a theorem that names two declarations of that file
        g = D.read_dump(stage / "dump")
        mine = [n for n, r in zip(g.names, g.rows) if r["file"] == edit and r["kind"] == "theorem" and not r["private"]][:2]
        text = "\n\nnamespace JC34Disposable\ntheorem both : True ∧ True := by\n" + "".join(f"  have _ := @{n}\n" for n in mine) + "  exact ⟨trivial, trivial⟩\nend JC34Disposable\n"
        t = time.time()
        units = compile_all({edit: text})
        out["seconds"]["recompile"] = round(time.time() - t, 1)
        out["dump_after"] = read(units)[:1]
        t = time.time()
        out["after_build"] = I.build(stage / "dump", stage / "b", stage / "kept", log=lambda *_: None)
        out["seconds"]["incidence_after"] = round(time.time() - t, 2)
        t = time.time()
        I.build(stage / "dump", stage / "clean", log=lambda *_: None)
        out["seconds"]["incidence_from_nothing"] = round(time.time() - t, 2)
        closure = I.closures(json.loads((stage / "dump/INDEX.json").read_text())["units"], sorted(u["id"] for u in units))
        me = next(u["id"] for u in units if u["file"] == edit)
        out["units_that_import_the_edited_one"] = sum(1 for u in units if me in closure[u["id"]])
        out["incremental_is_the_build_from_nothing"] = tree_of(stage / "b") == tree_of(stage / "clean")
        out["after"], inc2 = compare("b")
        new = inc2.at.get("JC34Disposable.both")
        out["the_disposable_declaration"] = None if not new else {
            "written": inc2.top[new[0]], "names_in_its_value": sorted(inc2.name[t] if isinstance(t, int) else t for t in inc2.refs[new[0]].get("value", ()))[:8],
            "asked_to_name": mine}
        g2 = D.read_dump(stage / "dump")
        i = g2.at.get("JC34Disposable.both")
        out["in_the_projection"] = None if i is None else {g2.names[j]: g2.layers_of(b) for j, b in g2.out[i].items()}
    out["seconds"]["total"] = round(time.time() - t0, 1)
    print(json.dumps(out, indent=1, ensure_ascii=False))
finally:
    shutil.rmtree(stage, ignore_errors=True)
