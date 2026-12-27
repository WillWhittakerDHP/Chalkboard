import collections, hashlib, json, os, pathlib, sys
root = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else "/lab/corpus/current")
if len(sys.argv) < 2:
    for p in sorted(root.rglob("*")):
        if p.is_file() and "reader" not in p.relative_to(root).parts and "atlas" not in str(p):
            print(p.stat().st_size, p.relative_to(root))
    for n in ("EDITION.json", "facts/FACTS.json"):
        if (root / n).is_file():
            print(n, (root / n).read_text()[:2500])
rows = [json.loads(x) for x in open(next(root.rglob("facts.jsonl")), encoding="utf-8")]
KEEP = ("name", "kind", "module", "digests", "axioms", "established", "refs", "binders", "roles", "assumes", "rests_on_open", "form")
line = lambda r: json.dumps({k: r.get(k) for k in KEEP}, sort_keys=True, ensure_ascii=False)
rows = [r for r in rows if r["module"] not in ("Docs", "CorpusAudit")]
h = lambda x: hashlib.sha256("\n".join(sorted(x)).encode()).hexdigest()
of = lambda corpus: [line(r) for r in rows if r["module"].startswith("CascadeMemory.") == corpus]
print(json.dumps({"written": len(rows), "names": len({r["name"] for r in rows}), "corpus": [len(of(True)), h(of(True))], "adopted": [len(of(False)), h(of(False))],
                  "digests_only": h([json.dumps([r["name"], r["module"], r["digests"]]) for r in rows])}))
