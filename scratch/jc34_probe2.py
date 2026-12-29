import json, pathlib, os
ED = pathlib.Path("/lab/corpus/current").resolve()
doc = json.loads((ED / "EDITION.json").read_text())
print(json.dumps({s: {k: r.get(k) for k in ("secs", "reused", "failed")} for s, r in doc["stages"].items()}))
print({k: v for k, v in doc.items() if k not in ("stages",)}.keys())
print(json.dumps(doc.get("coverage"))[:600])
for d in sorted(ED.iterdir()):
    if d.is_dir():
        n = sum(1 for p in d.rglob("*") if p.is_file()); b = sum(p.stat().st_size for p in d.rglob("*") if p.is_file())
        print(d.name, n, round(b / 1e6, 1))
man = json.loads((ED / "graph/manifest.json").read_text())
print(json.dumps({k: man[k] for k in ("counts", "population", "layers", "complete", "missing") if k in man})[:1500])
for p in ("/work/.work", "/lab", "/lab/corpus", os.environ.get("CASCADE_CONSOLIDATION_DATA") or "/nonexistent"):
    q = pathlib.Path(p)
    print(p, sorted(x.name for x in q.iterdir())[:40] if q.is_dir() else None)
print(sorted((ED / "tool").iterdir())[:10], sorted((ED / "reader").iterdir())[:10])
