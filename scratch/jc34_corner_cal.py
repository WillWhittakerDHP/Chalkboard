"""dependencies.py corner / exchange on the served edition: cost, and what a first unprompted scan finds.  Scratch; not for main."""
import contextlib, io, json, pathlib, random, resource, sys, time
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"))
import dependencies as D

def run(*argv):
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        D.main(["--from", "edition", *argv])
    return json.loads(buf.getvalue())

out = {}
t = time.time()
g = D.load("edition")
out["load_s"] = round(time.time() - t, 2)
for layers in (list(D.LAYERS), ["statement"], ["statement", "body"]):
    t = time.time()
    adj = g.view(layers)
    bits, pos, at = D.ancestry(adj)
    by = {}
    for i, b in enumerate(bits):
        by.setdefault(b, []).append(i)
    out["ancestry " + ",".join(layers)] = {
        "seconds": round(time.time() - t, 2), "max_rss_mb": resource.getrusage(resource.RUSAGE_SELF).ru_maxrss // 1024,
        "largest": max(b.bit_count() for b in bits), "resting_on_nothing": sum(1 for b in bits if not b),
        "different_supports": len(by), "supports_shared_by_two_or_more": sum(1 for v in by.values() if len(v) > 1),
        "declarations_sharing_a_support": sum(len(v) for v in by.values() if len(v) > 1 and v[0] is not None and bits[v[0]]),
        "on_themselves": sum(1 for i, b in enumerate(bits) if b >> pos[i] & 1)}

# an unprompted scan in the statement+body plane: pairs A -> B where B is a direct user of A in that plane, both theorems or definitions
adj = g.view(["statement", "body"])
bits, pos, at = D.ancestry(adj)
rng = random.Random(34)
pairs = [(i, j) for i in range(len(adj)) for j in adj[i] if bits[i] and bits[j] and g.rows[i]["tier"] == "research"]
rng.shuffle(pairs)
rows = []
t = time.time()
for i, j in pairs[:int(sys.argv[1]) if len(sys.argv) > 1 else 150]:
    # A = what i names (j), B = i: the exchange "from the named to the namer"
    try:
        r = run("exchange", g.names[j], g.names[i], "--layers", "statement,body", "--limit", "3")
    except SystemExit as e:
        continue
    rows.append({"a": r["a"], "b": r["b"], "gains": r["gains"], "loses": r["loses"], "applies_to": r["applies_to"],
                 "with": r["with_a_fourth_corner"], "without": r["without_one"], "twins": r["left_out_resting_on_exactly_what_a_does"],
                 "first": r["items"]})
out["scan_seconds"] = round(time.time() - t, 1)
out["scanned"] = len(rows)
out["with_some_fourth_corner"] = sum(1 for r in rows if r["with"])
rows.sort(key=lambda r: (-r["with"], r["a"]))
out["most_repeated"] = rows[:12]
if rows and rows[0]["with"]:
    r0 = rows[0]
    c = r0["first"][0]
    out["one_square_checked_by_corner"] = {k: v for k, v in run("corner", r0["a"], r0["b"], c["c"], "--check", c["d"][0], "--layers", "statement,body", "--limit", "5").items()
                                           if k in ("a", "b", "c", "rests_on", "from_a_to_b", "from_a_to_c", "exact", "support", "closed", "declarations_resting_on_exactly_this", "check", "nearest_prerequisites_count")}
print(json.dumps(out, indent=1, ensure_ascii=False))
