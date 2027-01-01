"""python3 six_test.py      a made world in which each reason is true or false by construction"""
import random, known as K, six as S
n = [0, 0]
def ok(c, what): n[not c] += 1; print("PASS" if c else "FAIL", what)
def d(s, p): return {"statement": s, "proof": p, "bytes": 10}
G = {"s0": d([], []), "s1": d([], [])}
for i in range(60): G[f"a{i:02}"] = d(["s0"], []); G[f"b{i:02}"] = d(["s1"], [])
for i in range(80):                                                                  # even questions need two a's, odd ones an a and a b
    G[f"q{i:02}"] = d(["s0"], [f"a{i % 5:02}", f"a{i % 7:02}"] if i % 2 == 0 else [f"a{i % 5:02}", f"b{i % 3:02}"])
Q = [q for q in G if q[0] == "q"]
fam = lambda c: lambda v: [x for x in sorted(v.offered) if x[0] == c]
V = {"A": fam("a"), "B": fam("b"), "late": lambda v: fam("a")(v)[::-1], "none": lambda v: []}
B = [10, 50, 100]; R = S.measure(G, V, B, Q); two = ["A", "B"]
e = S.early(G, R, V, B)
ok(e["A"]["by budget"][100] > e["B"]["by budget"][100] > 0 and e["A"]["first was needed"] > 0 == e["late"]["first was needed"], "2: what each view had shown by each budget")
c = S.complement(G, R, two, 100)
ok(c["strongest"] == "A" and c["instead of more of it"]["B"]["gained"] > c["instead of more of it"]["B"]["lost"], "1: half the budget to a weaker view recovers what more of the strongest does not")
c = S.complement(G, R, ["A", "late"], 100)["instead of more of it"]["late"]
ok(c["gained"] == 0 and c["lost"] > 0, "1: a view with nothing of its own recovers nothing, and its cost shows")
H = {**G, **{f"q{i:02}": d(["s0"], [f"b{i % 3:02}"] if i % 4 == 1 else [f"a{i % 5:02}"]) for i in range(80)}}
T = S.measure(H, V, B, Q); x = S.reversals(H, T, two, 100, lambda t: "one in four" if int(t[1:]) % 4 == 1 else "the rest")
ok(x["leads overall"] == "A" and x["conditions"]["one in four"]["holds"] and "the rest" not in x["conditions"], "3: a real reversal is found on one half and holds on the other")
r = random.Random(5); false = held = 0
for s in range(60):                                                                  # conditions that mean nothing
    lab = {q: r.randrange(12) for q in Q}
    N = {**G, **{q: d(["s0"], [r.choice("ab") + f"{r.randrange(5):02}"]) for q in Q}}
    y = S.reversals(N, S.measure(N, V, B, Q), two, 100, lambda t: lab[t])["conditions"]; false += len(y); held += sum(z["holds"] for z in y.values())
print(f"     conditions that mean nothing: {false} looked like a reversal on one half, {held} still did on the other")
ok(false > 50 and held < .6 * false, "3: so a reversal counts only on questions that did not suggest it, and one check is not proof")
g = S.disagree(G, R, "A", "B", 100); ok(g["B"] and all(x[1][0] == "b" for x in g["B"]) and all(x[1][0] == "a" for x in g["A"]), "4: what only one view shows is named")
near = lambda v: sorted((x for x in v.offered if set(v.row(x)["statement"]) & set(v.asked)), key=str)
t = S.tolerance(G, {"near": near, "A": V["A"]}, B, Q, .5)
ok(t["edges missing"]["near"] < t["whole"]["near"] and t["edges missing"]["A"] == t["whole"]["A"], "5: a view that reads the index suffers from missing edges; one that does not, does not")
ok(S.damaged(G) == {k: {**x} for k, x in G.items()}, "5: no damage asked for, none done")
p = S.packets(G, R[0], "A", "B", 3, list(G)); q = {x for k in p for x in p[k]}
ok(all(len(x) == 3 for x in p.values()) and len(q) == 12, "6: three matched sets and a common start, nothing in two of them")
ok(S.packets(G, R[0], "A", "none", 3, list(G)) is None, "6: no packet when a set cannot be filled")
print(f"\n{n[0]} passed, {n[1]} failed"); raise SystemExit(bool(n[1]))
