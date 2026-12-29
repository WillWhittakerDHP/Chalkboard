"""The gateway's reader of who refers to whom (cascade_gateway/facts.py), run over the served edition and compared with
dependencies.py on the same edition.  Scratch for JC-3.4; not for main."""
import importlib.util, json, pathlib, sys, time, types

HERE = pathlib.Path(__file__).resolve().parent.parent
ED = pathlib.Path("/lab/corpus/current").resolve()
pkg = types.ModuleType("cascade_gateway"); pkg.__path__ = [str(HERE / "CascadeServer/gateway/cascade_gateway")]
core = types.ModuleType("cascade_gateway.core"); core.GatewayError = RuntimeError
edition = types.ModuleType("cascade_gateway.edition")
edition._read = lambda p: json.loads(p.read_text()) if p.is_file() else None
edition.served = lambda: (ED, edition._read(ED / "EDITION.json"))
edition.stamp = lambda: {}
sys.modules.update({"cascade_gateway": pkg, "cascade_gateway.core": core, "cascade_gateway.edition": edition})
pkg.core, pkg.edition = core, edition
spec = importlib.util.spec_from_file_location("cascade_gateway.facts", HERE / "CascadeServer/gateway/cascade_gateway/facts.py")
F = importlib.util.module_from_spec(spec); sys.modules[spec.name] = F; spec.loader.exec_module(F)

t = time.time()
f, why = F.load()
out = {"read_secs": round(time.time() - t, 2), "why": why, "complete": f.complete, "graph": bool(f.references)}
sys.path.insert(0, str(HERE / "CascadeMemory/consolidation"))
import dependencies as D
g = D.from_edition(ED)
names = ["Form.Pres.point_bottom", "Question.field", "Question.verdict_noAdmissible_iff", "Cascade.Answer.Field", "Cascade.Language.Signature"]
old = types.SimpleNamespace(rows=f.rows, references=None, no_references="x")
old = F.Facts(f.path, f.meta, f.rows, f.wanted, f.headers, "no graph (the reader before)")
rows = {}
for n in names:
    i = g.find(n); full = g.names[i]
    for direction, reverse in (("used_by", True), ("uses", False)):
        adj = g.view(reverse=reverse)
        want_near = {g.names[j] for j in adj[i]}
        want_far = {g.names[j] for j in D.reach(adj, [i]) if j != i}
        got_near = {r["name"] for r in f.trace(full, direction)}
        got_far = {r["name"] for r in f.trace(full, direction, True)}
        was_near = {r["name"] for r in old.trace(full, direction)}
        was_far = {r["name"] for r in old.trace(full, direction, True)}
        rows[f"{full} {direction}"] = {"direct": len(got_near), "all": len(got_far), "equal_to_dependencies_py": got_near == want_near and got_far == want_far,
                                       "written_refs_direct": len(was_near), "written_refs_all": len(was_far),
                                       "written_refs_miss_direct": len(want_near - was_near), "written_refs_miss_all": len(want_far - was_far),
                                       "written_refs_extra_all": len(was_far - want_far)}
# every declaration, direct, both directions: the gateway's reading against the graph object
bad = 0
miss = extra = 0
for i, n in enumerate(g.names):
    if set(f.near(n, "uses")) != {g.names[j] for j in g.out[i]} or set(f.near(n, "used_by")) != {g.names[j] for j in g.into[i]}:
        bad += 1
    w = set(old.near(n, "uses")); e = {g.names[j] for j in g.out[i]}
    miss += len(e - w); extra += len(w - e)
out.update({"declarations": len(g.names), "declarations_where_the_gateway_reading_differs": bad,
            "written_refs_pairs_missing": miss, "written_refs_pairs_extra": extra, "cases": rows,
            "users_point_bottom": {k: len(v) for k, v in f.users(g.names[g.find("Form.Pres.point_bottom")]).items()}})
print(json.dumps(out, indent=1))
