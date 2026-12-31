"""python3 partv_test.py      planted faults, on synthetic records only"""
import collections, copy, itertools, partv as P
n = [0, 0]
def ok(c, what):
    n[not c] += 1; print("PASS" if c else "FAIL", what)
ARMS = ("available", "supplied", "withheld")
al = P.allocate([f"t{i}" for i in range(12)], ["h1", "h2"], ARMS, 7)
ok(len(al) == 72 and len({a["code"] for a in al}) == 72, "one fresh investigator to each cell, each with its own code")
ok(set(collections.Counter((a["host"], a["arm"], a["turn"]) for a in al).values()) == {4}, "each arm goes first, second and third equally often on each host")
c = P.commit(al, "n0nce"); moved = copy.deepcopy(al); moved[0]["arm"], moved[1]["arm"] = moved[1]["arm"], moved[0]["arm"]
ok(P.verify(al, "n0nce", c) and not P.verify(moved, "n0nce", c) and not P.verify(al, "other", c), "a changed allocation or nonce does not match the commitment")
def rec(a, **k):
    return {"code": a["code"], "task": a["task"], "host": a["host"], "served_models": ["m"], "edition": "e", "delivered": a["arm"] == "supplied",
            "quality": 1, "scored_before_rescue": True, "stop": "verified", "fresh_tokens": 100, "context_tokens": 900, "calls": 3, "active_seconds": 60, **k}
R = [rec(a) for a in al]
ok(P.problems(al, R) == [], "clean records raise nothing")
sup = next(i for i, a in enumerate(al) if a["arm"] == "supplied")
for what, change, says in (
        ("a dropped run", lambda r: r.pop(0), "not reported"), ("a run nobody assigned", lambda r: r.append({**r[0], "code": "zz"}), "never assigned"),
        ("a second report", lambda r: r.append(r[0]), "twice"), ("an unobserved cost written as 0", lambda r: r[0].update(fresh_tokens=0), "write null"),
        ("no served model", lambda r: r[0].update(served_models=[]), "configured one is not evidence"), ("scored after rescue", lambda r: r[0].update(scored_before_rescue=False), "before rescue"),
        ("supplied, not shown delivered", lambda r: r[sup].update(delivered=None), "not verified"), ("another edition in one arm", lambda r: r[0].update(edition="f"), "different editions"),
        ("a missing field", lambda r: r[0].pop("stop"), "no field stop")):
    r = copy.deepcopy(R); change(r); ok(any(says in p for p in P.problems(al, r)), "found: " + what)
ok(P.leaks({"answer": "The lemma follows from the first."}, ARMS) == [], "a plain answer does not name its arm")
ok(P.leaks({"answer": "The guidance says so."}, ARMS) and P.leaks({"answer": "always check the import closure before merging"}, ARMS, ["Always check the import closure first"]),
   "found: a packet that names the guidance, or repeats it")
low = lambda s: min((v, k) for k, v in s.items() if v != "unknown")[1]
ok(P.stop(low, {"a": 1}, {"b": [2, 3, "unknown"], "c": [4]})[:2] == (True, "a"), "a stop nothing hidden could change is justified")
ok(P.stop(low, {"a": 2}, {"b": [1, 3]})[0] is False, "one that a hidden reply could change is not, and the two replies are named")
def world(f): return [rec(a, **f(a, int(a["task"][1:]))) for a in al]
x = P.contrast(al, R, "h1", "supplied", "withheld", .25)
ok(x["comparable"] and x["loss_rate_at_most"] == .221 and x["cost"]["calls"]["p"] == 1.0, "12 pairs with no loss still allow a loss rate of 22%")
ok(not P.contrast(al, R, "h1", "supplied", "withheld", .10)["comparable"], "so a margin of 10% is not met by 12 pairs, however they come out")
x = P.contrast(al, world(lambda a, i: {"quality": None} if a["arm"] == "supplied" and i < 2 else {}), "h1", "supplied", "withheld", .25)
ok(x["lost"] == 2 and x["best_lost_won"] == (0, 0) and x["worst_lost_won"][0] == 2, "a run without a verdict counts against its arm, and the bounds are shown")
x = P.contrast(al, world(lambda a, i: {"fresh_tokens": 50, "context_tokens": 1800} if a["arm"] == "supplied" else {}), "h1", "supplied", "withheld", .25)
ok(not x["units_agree"] and "by unit only" in x["may_say"], "fewer fresh tokens and more context: no single direction may be claimed")
x = P.contrast(al, world(lambda a, i: {"active_seconds": None}), "h1", "supplied", "withheld", .25)
ok(x["cost"]["active_seconds"] == {"pairs": 0, "unknown": 12, "ratio": None, "p": None} and not x["units_agree"], "an unknown stays unknown")
ok(abs(P.guesses(8, 22, 9.17 / 22) - .76) < .03 and P.guesses(12, 12) < 1e-5, "judges' guesses at the arm against chance")
print(f"\n{n[0]} passed, {n[1]} failed"); raise SystemExit(bool(n[1]))
