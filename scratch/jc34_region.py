"""A blind scan for steps A -> B that recur with filled fourth corners, on the served edition.  Reads only.  Scratch for JC-3.4; not for main.

    jc34_region.py [PAIRS] [SEED]
"""
import contextlib, io, json, pathlib, random, sys, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"))
import dependencies as D

def run(*argv):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        D.main(["--from", "edition", *argv])
    return json.loads(buf.getvalue())

n, seed = int(sys.argv[1]) if len(sys.argv) > 1 else 60, int(sys.argv[2]) if len(sys.argv) > 2 else 34
g = D.load("edition")
out = {"edition": D.identity(g), "pairs": n, "seed": seed}
adj = g.view(["statement", "body"])
bits, pos, at = D.ancestry(adj)
rng = random.Random(seed)
pairs = [(i, j) for i in range(len(adj)) for j in adj[i] if bits[i] and bits[j] and g.rows[i]["tier"] == "research"]
rng.shuffle(pairs)
rows, refused = [], 0
t = time.time()
for i, j in pairs[:n]:
    try:
        r = run("exchange", g.names[j], g.names[i], "--layers", "statement,body", "--limit", "12")
    except SystemExit:
        refused += 1
        continue
    rows.append({k: r[k] for k in ("a", "b", "gains", "loses", "gained", "lost", "places", "with_a_fourth_corner", "without_one") if k in r} | {"items": r.get("items")})
out["seconds"] = round(time.time() - t, 1)
out["scanned"], out["refused"] = len(rows), refused
out["with_some_fourth_corner"] = sum(1 for r in rows if r["with_a_fourth_corner"])
rows.sort(key=lambda r: (-r["with_a_fourth_corner"], r["a"]))
out["steps"] = [r for r in rows if r["with_a_fourth_corner"]][:4]
print(json.dumps(out, indent=1, ensure_ascii=False))
