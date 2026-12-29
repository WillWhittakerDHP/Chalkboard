"""The dump reader as a projection of the incidence, on real Lean rows: against main's reader of the same dump, and after a
disposable declaration is appended to one file, against a reading from nothing.  Compiles into a temporary place; nothing in
the checkout or the corpus is written.  Scratch for JC-3.4; not for main.

    jc34_cutover_real.py ENTRY.lean --edit FILE.lean
"""
import importlib.util, json, os, pathlib, shutil, subprocess, sys, tempfile, time

HERE = pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"
sys.path.insert(0, str(HERE))
import dependencies as D, existing, finder, incidence as I, tree
spec = importlib.util.spec_from_file_location("main_dependencies", pathlib.Path(__file__).with_name("jc34_main_dependencies.py"))
OLD = importlib.util.module_from_spec(spec)
spec.loader.exec_module(OLD)

entry, edit = sys.argv[1], sys.argv[sys.argv.index("--edit") + 1]
t0 = time.time()
env, paths, foundation, project = finder.lean_setup()
order, entries = existing.closure([entry])
exe, tool_key = finder.build_tool(env, foundation)
work = tree.DATA / "inquiry"
work.mkdir(parents=True, exist_ok=True)
stage = pathlib.Path(tempfile.mkdtemp(prefix="jc34-", dir=work))
out = {"entry": entry, "files": len(order), "seconds": {}}
META = {"lean": foundation["lean"], "foundation": foundation["build_id"], "foundation_kind": foundation["kind"], "build": None, "maintained_sources": None}


def compile_all(extra=None):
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


def pairs(g):
    return {(g.names[i], g.names[j]): b for i, es in enumerate(g.out) for j, b in es.items()}


def against(old, new):
    a, b = pairs(old), pairs(new)
    gained = {k: (a[k], b[k]) for k in a.keys() & b.keys() if a[k] != b[k]}
    return {"names_equal": old.names == new.names, "pairs_main": len(a), "pairs_here": len(b), "new_pairs": sorted(map(list, b.keys() - a.keys()))[:5],
            "new_pairs_count": len(b.keys() - a.keys()), "lost_pairs": len(a.keys() - b.keys()),
            "pairs_with_other_layers": len(gained), "of_those_only_gain_layers": sum(1 for x, y in gained.values() if x & y == x),
            "examples": [[*k, *v] for k, v in sorted(gained.items())[:4]],
            "rows_equal_but_outside": all({k: v for k, v in r.items() if k != "outside"} == {k: v for k, v in s.items() if k != "outside"} for r, s in zip(old.rows, new.rows)),
            "outside_differs_at": sum(1 for r, s in zip(old.rows, new.rows) if r["outside"] != s["outside"]),
            "parts_without_an_owner": [old.about["generated_parts_without_an_owner"], new.about["generated_parts_without_an_owner"]]}

try:
    t = time.time()
    units = compile_all()
    finder.read_units(units, env, exe, tool_key, dict(META), dump=stage / "dump", jobs=1, say=lambda *_: None)
    out["seconds"]["compile_and_dump"] = round(time.time() - t, 1)
    kept = stage / "incidence" / "kept"
    t = time.time(); old = OLD.read_dump(stage / "dump"); out["seconds"]["main_reader"] = round(time.time() - t, 2)
    t = time.time(); new = D.read_dump(stage / "dump"); out["seconds"]["reader_here_first"] = round(time.time() - t, 2)
    out["kept_units_after_first"] = len(list(kept.glob("*.json")))
    t = time.time(); again = D.read_dump(stage / "dump"); out["seconds"]["reader_here_again"] = round(time.time() - t, 2)
    out["again_is_the_same"] = (again.names, again.out, again.rows) == (new.names, new.out, new.rows)
    out["against_main"] = against(old, new)
    mine = [n for n, r in zip(new.names, new.rows) if r["file"] == edit and r["kind"] == "theorem" and not r["private"]][:2]
    text = "\n\nnamespace JC34Disposable\ntheorem both : True ∧ True := by\n" + "".join(f"  have _ := @{n}\n" for n in mine) + "  exact ⟨trivial, trivial⟩\nend JC34Disposable\n"
    units = compile_all({edit: text})
    said = []
    finder.read_units(units, env, exe, tool_key, dict(META), dump=stage / "dump", jobs=1, say=said.append)
    out["dump_after"] = said[:1]
    out["units_the_incidence_reads_anew"] = len(I.records(stage / "dump", kept)[4])
    t = time.time(); after = D.read_dump(stage / "dump"); out["seconds"]["reader_here_after"] = round(time.time() - t, 2)
    shutil.rmtree(kept)
    clean = D.read_dump(stage / "dump")
    out["after_the_edit_is_a_reading_from_nothing"] = (after.names, after.out, after.rows, after.about) == (clean.names, clean.out, clean.rows, clean.about)
    i = after.at.get("JC34Disposable.both")
    out["the_disposable_declaration"] = None if i is None else {"asked_to_name": mine, "names": {after.names[j]: after.layers_of(b) for j, b in after.out[i].items()}}
    out["after_against_main"] = against(OLD.read_dump(stage / "dump"), after)
    out["seconds"]["total"] = round(time.time() - t0, 1)
    print(json.dumps(out, indent=1, ensure_ascii=False))
finally:
    shutil.rmtree(stage, ignore_errors=True)
