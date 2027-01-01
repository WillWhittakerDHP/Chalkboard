"""python3 known_test.py      synthetic graphs only"""
import random, time, known as K
n = [0, 0]
def ok(c, what): n[not c] += 1; print("PASS" if c else "FAIL", what)
def d(s, p, b=10): return {"statement": s, "proof": p, "bytes": b}
G = {"A": d([], []), "B": d(["A"], []), "L": d(["A"], ["B"]), "M": d(["B"], ["L"], 40), "T": d(["B"], ["L", "M"], 50), "U": d(["T"], ["A"])}
near = lambda v: sorted(x for x in v.offered if x not in v.asked and set(v.row(x)["statement"]) & set(v.asked))
all_ = lambda v: list(v.offered)
by = {r["target"]: r for r in K.audit(G, near)}
ok(by["T"]["needed"] == 2 and by["T"]["hidden"] == ["L"], "a needed result the filter does not show is named")
ok(by["U"]["needed"] == 1 and by["U"]["hidden"] == ["A"], "a use behind the statement counts too")
ok(by["T"]["bytes"] == 40 and by["T"]["offered_bytes"] == 70, "bytes shown, out of what was offered: not the target, nor what rests on it")
s = K.summary(K.audit(G, all_)); ok(s["needed uses hidden"] == 0 and s["share of what was offered"] == 1, "showing everything hides nothing and saves nothing")
s = K.summary(K.audit(G, lambda v: [])); ok(s["needed uses hidden"] == s["needed uses"] and s["bytes shown, largest"] == 0, "showing nothing saves everything and hides every use")
ok(K.peeks(G, near) == [], "a filter on what was asked does not look at the answer")
def cheat(v): return [x for x in v.offered if x in v._g["T"]["proof"]]
ok("T" in K.peeks(G, cheat), "one that reads the target's proof is caught")
def raises(f):
    try: f()
    except (ValueError, KeyError): return True
ok(raises(lambda: K.audit(G, lambda v: ["T"])) and raises(lambda: K.audit(G, lambda v: ["A", "A"] if "A" in v else [])), "showing the target, or a thing twice, is refused")
ok(raises(lambda: K.audit(G, lambda v: [v.row("U") and "A"])), "and so is asking about what came later")
r = K.replay(G, near, {"q": (["B"], ["M", "L", "U"], ["T"])})["q"]
ok(r == {"kept": ["M"], "hidden": ["L"], "not there then": ["U"]}, "a past discovery: kept, hidden, and what did not exist yet")
ok(all(a["shown"] == b["shown"] for a, b in zip(K.audit(G, near), K.audit(G, K.same_size(G, near)))), "the random control shows as many")
r, size = random.Random(1), 35000                          # as many declarations as the corpus, no data of it
B = {}
for i in range(size):
    pick = lambda k: sorted({f"n{int(i * r.random() ** .5)}" for _ in range(k)}) if i else []
    B[f"n{i}"] = d(pick(2), pick(4), 300)
t = time.time(); rows = K.audit(B, lambda v: [x for x in v.asked], [f"n{i}" for i in range(0, size, 70)]); t = time.time() - t
ok(len(rows) == 500, f"500 of 35,000 synthetic declarations in {t:.1f} s: all of them in about {t * 70 / 60:.0f} min on one core")
print(f"\n{n[0]} passed, {n[1]} failed"); raise SystemExit(bool(n[1]))
