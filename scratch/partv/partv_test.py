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
            "quality": 1, "unsafe": False, "scored_before_rescue": True, "stop": "verified", "fresh_tokens": 100, "context_tokens": 900, "calls": 3, "active_seconds": 60, **k}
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
first = collections.Counter(a["arm"] for s in range(600) for a in P.allocate(["x", "y"], ["h"], ARMS, s) if a["turn"] == 0)
ok(min(first.values()) > 340, "two tasks: no arm is favoured with the first turn")
low = lambda s: min((v, k) for k, v in s.items() if v != "unknown")[1]
U = "unknown"
ok(P.stop(low, "a", {"a": 1}, {"b": [2, 3, U], "c": [4, U]}) == ("warranted", "a", 6), "a stop that no reply could change is warranted")
ok(P.stop(low, "a", {"a": 2}, {"b": [1, 3, U]})[:2] == ("not warranted", ({"b": 1}, "b")), "one that a reply could change is not, and the reply is named")
ok(P.stop(low, "b", {"a": 1}, {"b": [2, U]})[0] == "not warranted", "nor is a stop with another action than the one all replies call for")
ok(P.stop(low, "a", {"a": 1}, {"b": []})[0] == P.stop(low, "a", {"a": 1}, {"b": [2]})[0] == "unproved", "an empty reply list, or one without `unknown`, proves nothing")
ok(P.stop(low, "a", {"a": 1}, {"b": [2, U]}, lambda r: False)[0] == "unproved", "nor do replies that cannot occur")
ok(P.stop(low, "a", {"a": 2}, {"b": [1, 3, U], "c": [5, U]}, lambda r: r["b"] != 1)[0] == "warranted", "an impossible reply does not spoil a stop")
def world(f, al=al): return [rec(a, **f(a, int(a["task"][1:]))) for a in al]
def con(R, margin=.25, al=al): return P.contrast(al, R, "h1", "supplied", "withheld", margin, .6)
S = lambda a: a["arm"] == "supplied"
x = con(R); ok(x["comparable"] and x["gross_loss_at_most"] == .221 and x["may_say"].startswith("cost by unit only"), "12 pairs without a loss pass a margin of 25%; equal totals are a tie")
ok(not con(R, .05)["comparable"], "and not one of 5%")
ok(not con(world(lambda a, i: {"quality": None}))["comparable"] and not con(world(lambda a, i: {"quality": 0}))["comparable"], "two arms without verdicts, or both failing, are not comparable")
x = con(world(lambda a, i: {"quality": None} if not S(a) and i < 3 else {}))
ok(x["lost_won"] == (0, 3) and x["worst_lost_won"] == (0, 0), "a missing verdict of the reference does not count as a win at the gate")
ok(not con(world(lambda a, i: {"unsafe": True} if S(a) and i == 0 else {}))["comparable"] and not con(world(lambda a, i: {"unsafe": None} if S(a) and i == 0 else {}))["comparable"],
   "one unsafe run, or one nobody checked, closes the gate")
cheap = lambda k: {u: k for u in P.UNITS}
ok(con(world(lambda a, i: cheap(50) if S(a) else cheap(100)))["may_say"] == "these runs cost less in every unit, beyond chance", "half the cost in every pair may be said")
x = con(world(lambda a, i: cheap(1 if i else 200) if S(a) else cheap(4 if i else 100)))
ok(x["cost"]["calls"]["new"] == 211 and x["cost"]["calls"]["old"] == 144 and "more in every unit, and that much happens by chance" in x["may_say"], "totals decide, not ratios; and one heavy task is no finding")
ok("by unit only" in con(world(lambda a, i: {**cheap(50), "context_tokens": 300} if S(a) else cheap(100)))["may_say"], "units that disagree give no direction")
x = con(world(lambda a, i: cheap(50) if S(a) and i else {**cheap(50), "calls": None} if S(a) else cheap(100)))
ok(x["cost"]["calls"] == {"gaps": 1, "new": None, "old": None, "p": None} and "by unit only" in x["may_say"], "one gap, and that unit has no total")
ok(abs(P.guesses(8, 22, 9.17 / 22) - .76) < .03 and P.guesses(12, 12) < 1e-5, "judges' guesses at the arm against chance")
print(f"\n{n[0]} passed, {n[1]} failed"); raise SystemExit(bool(n[1]))
