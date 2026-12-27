import gzip, hashlib, json, sys
path = sys.argv[1] if len(sys.argv) > 1 else "/lab/corpus/current/comparison/reading.json.gz"
doc = json.loads(gzip.open(path, "rt").read())
parts = {True: [], False: []}
for r in doc["rows"]:
    if r["module"] not in ("Docs", "CorpusAudit"):
        parts[r["module"].startswith("CascadeMemory.")].append(json.dumps(r, sort_keys=True, ensure_ascii=False))
h = lambda x: hashlib.sha256("\n".join(sorted(x)).encode()).hexdigest()
print(json.dumps({"corpus": [len(parts[True]), h(parts[True])], "adopted": [len(parts[False]), h(parts[False])], "all": h(parts[True] + parts[False]),
                  "identity": {k: v for k, v in (doc.get("identity") or {}).items() if isinstance(v, str)}}))
