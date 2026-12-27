import collections, hashlib, json, sys
v = json.load(open((sys.argv[1] if len(sys.argv) > 1 else "/lab/corpus/current/reasoning") + "/leads.json"))["leads"]
sha = lambda rows: hashlib.sha256("\n".join(sorted(rows)).encode()).hexdigest()[:16]
for f in sorted({k for x in v for k in x}):
    print(f, sha([json.dumps([x["id"], x.get(f)], sort_keys=True, ensure_ascii=False) for x in v]))
t = [x["trial"] for x in v if "trial" in x]
if t and isinstance(t[0], dict):
    for f in sorted({k for x in t for k in x}):
        print("trial", f, sum(f in x for x in t), sha([json.dumps([x["id"], x["trial"].get(f)], sort_keys=True, ensure_ascii=False) for x in v if "trial" in x]))
    print(collections.Counter(str(x.get("status") or x.get("verdict") or x.get("result"))[:40] for x in t).most_common(8))
