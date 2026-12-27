import collections, json, os, pathlib, sys
E = pathlib.Path("/lab/corpus/current").resolve()
sys.path.insert(0, str(E / "reader/CascadeMemory/consolidation"))
sys.path.insert(0, "CascadeMemory/consolidation")
import compare as C
f = C.load_facts(E / "comparison/reading.json.gz")
print("identity", f.identity, "decls", len(f.decls), "modules", len(f.imports), "adopted modules", len(f.adopted), "failures", f.failures)
top = lambda m: "corpus" if m not in f.adopted else "adopted"
mods = collections.Counter(top(m) for m in f.imports)
print("modules", mods, "decls", collections.Counter(top(d["module"]) for d in f.decls))
dup = {n: [f.decls[i] for i in ix] for n, ix in f.by_name.items() if len(ix) > 1}
print("names in more than one module", len(dup))
kinds = collections.Counter()
rows = []
for n, ds in dup.items():
    where = tuple(sorted({top(d["module"]) for d in ds}))
    same = len({(d.get("td"), d.get("vd")) for d in ds}) == 1
    own = {(d.get("own") or {}).get("by") if isinstance(d.get("own"), dict) else d.get("own") for d in ds}
    kinds[(where, same, tuple(sorted(map(str, own))), n.startswith("_private"))] += 1
    if not n.startswith("_private"):
        rows.append((n, sorted(d["module"] for d in ds), same, sorted(map(str, own)), ds[0]["kind"]))
for k, v in kinds.most_common(): print(v, k)
for r in rows[:60]: print(r)
pairs = collections.Counter(tuple(r[1]) for r in rows)
print("module groups", len(pairs)); [print(v, k) for k, v in pairs.most_common(40)]
