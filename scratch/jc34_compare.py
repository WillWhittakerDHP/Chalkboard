"""The served edition read two ways: the reconstruction main has (scratch copy) and the published graph (this branch)."""
import collections, importlib.util, json, pathlib, sys, time
HERE = pathlib.Path(__file__).resolve().parent
CONS = HERE.parent / "CascadeMemory" / "consolidation"
sys.path.insert(0, str(CONS))
import dependencies as NEW
spec = importlib.util.spec_from_file_location("old_dependencies", HERE / "jc34_old_dependencies.py")
OLD = importlib.util.module_from_spec(spec); spec.loader.exec_module(OLD)
E_ = NEW.EDITION.resolve()
t = time.time(); new = NEW.from_edition(E_); tn = time.time() - t
t = time.time(); old = OLD.from_edition(E_); to = time.time() - t
def edges(g):
    return {(g.names[i], g.names[j]): b for i, es in enumerate(g.out) for j, b in es.items()}
en, eo = edges(new), edges(old)
only_new, only_old = en.keys() - eo.keys(), eo.keys() - en.keys()
both = en.keys() & eo.keys()
diff_bits = [k for k in both if en[k] != eo[k]]
def layer_counts(keys, e):
    c = collections.Counter()
    for k in keys:
        for name, bit in NEW.GRAPH_BITS.items():
            c[name] += bool(e[k] & bit)
    return dict(c)
def users(g, name, transitive):
    i = g.at[name]
    adj = g.view(reverse=True)
    return set(NEW.reach(adj, [i])) - {i} if transitive else set(adj[i])
probe = ["Form.Pres.point_bottom", "Question.field", "Question.verdict_noAdmissible_iff"]
per = {}
for n in probe:
    for g, tag in ((new, "new"), (old, "old")):
        try:
            i = g.find(n)
            nm = g.names[i]
            per.setdefault(n, {})[tag] = {"direct_users": len(users(g, nm, False)), "all_users": len(users(g, nm, True)), "uses": len(g.out[i])}
        except SystemExit as e:
            per.setdefault(n, {})[tag] = str(e)[:200]
src_changed = collections.Counter(a for a, _ in only_new)
print(json.dumps({
    "edition": str(E_), "secs": {"published_graph": round(tn, 2), "reconstruction": round(to, 2)},
    "new": {"identity": NEW.identity(new), "standing": NEW.standing(new), "declarations": len(new.names), "pairs": len(en)},
    "old": {"layers": old.about["layers"], "standing": OLD.standing(old), "declarations": len(old.names), "pairs": len(eo), "limits": old.about["limits"]},
    "names_only_in_one": [len(set(new.names) - set(old.names)), len(set(old.names) - set(new.names))],
    "pairs_only_in_published_graph": len(only_new), "by_layer": layer_counts(only_new, en),
    "pairs_only_in_reconstruction": len(only_old), "by_layer_old": layer_counts(only_old, eo),
    "pairs_in_both_with_other_layers": len(diff_bits),
    "declarations_gaining_a_use": len(src_changed),
    "sample_missing_from_reconstruction": sorted(only_new)[:6], "sample_invented_by_reconstruction": sorted(only_old)[:6],
    "probe": per,
    "coverage_new": {k: v for k, v in NEW.cmd_coverage(new, None).items() if k not in ("population",)},
}, indent=1, ensure_ascii=False))
