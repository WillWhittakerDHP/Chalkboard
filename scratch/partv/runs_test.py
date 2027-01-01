"""python3 runs_test.py      invented records only"""
import math, random, runs as R
n = [0, 0]
def ok(c, what): n[not c] += 1; print("PASS" if c else "FAIL", what)
T = [f"t{i}" for i in range(6)]
P = R.plan(T, ["h1", "h2"], 3)
ok(len(P) == 24 and len({x["code"] for x in P}) == 24 and all(sum(x["host"] == h and x["view"] == "filtered" and x["turn"] == 0 for x in P) == 3 for h in ("h1", "h2")), "six tasks, two views, two hosts: 24 fresh agents, each view first as often")
first = sum(x["turn"] == 0 for s in range(600) for x in R.plan(["a"], ["h"], s) if x["view"] == "filtered")
ok(250 < first < 350, "one task: which view goes first is drawn")
ok(R.seal(P, "x") == R.seal(R.plan(T, ["h1", "h2"], 3), "x") != R.seal(P[::-1], "x"), "the seal holds the plan")
def rec(x, **k): return {"code": x["code"], "outcome": "right", "missed": 0, "unsafe": False, "model": "m", "bytes_shown": 100, "calls": 10, "seconds": 60, "tokens": 500, **k}
A = [rec(x) for x in P]
ok(R.gaps(P, A) == [], "complete records have no gaps")
g = R.gaps(P, [{**A[0], "tokens": None, "outcome": "fine"}, *A[2:], A[2]])
ok(len(g) == 4 and any("no record" in x for x in g) and any("twice" in x for x in g), "a missing run, a double one, an unseen unit and an unknown outcome are all said")
ok(R.leaks({"answer": "By the first lemma."}) == [] and R.leaks({"answer": "The filtered list had it."}), "a packet that gives the view away is caught")
t = R.table(P, A)["h1"]; ok(not t["large differences"] and "no large difference" in t["may be said"] and not t["look at these first"], "no difference is a finding")
f = {x["code"] for x in P if x["view"] == "filtered"}
t = R.table(P, [rec(x, **({"bytes_shown": 30, "tokens": None} if x["code"] in f else {})) for x in P])["h1"]
ok(t["large differences"] == {"bytes_shown": "at most half"} and t["cost"]["tokens"]["pairs seen"] == 0, "a large difference is named in its own unit; an unseen unit is not")
k = next(x for x in P if x["view"] == "filtered" and x["host"] == "h1")
t = R.table(P, [rec(x, **({"outcome": "don't know"} if x is k else {})) for x in P])["h1"]
ok(t["outcomes"]["filtered"]["don't know"] == 1 and len(t["look at these first"]) == 1, "`don't know` stays in the count and its pair is looked at first")
t = R.table(P, [rec(x) for x in P if x is not k])["h1"]; ok(t["outcomes"]["filtered"]["not judged"] == 1, "so does a run without a record")
r, N = random.Random(1), 4000
for sd in (.3, .6, .9):
    hit = 0
    for _ in range(N):
        v = [(math.exp(r.gauss(0, sd)), math.exp(r.gauss(0, sd))) for _ in range(6)]; a, b = map(sum, zip(*v))
        hit += (2 * a <= b and sum(x < y for x, y in v) >= 5) or (2 * b <= a and sum(x > y for x, y in v) >= 5)
    print(f"     no true difference, run-to-run spread {sd}: `large` appears by chance in {hit / N:.1%} of six-pair sets")
print(f"\n{n[0]} passed, {n[1]} failed"); raise SystemExit(bool(n[1]))
