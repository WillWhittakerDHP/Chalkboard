#!/usr/bin/env python3
"""dependencies.py against plain enumeration on small random graphs, and on graphs where the diagram of labels misleads.

    python3 CascadeMemory/consolidation/tests/dependencies_test.py           (no Lean)
"""
import collections
import contextlib
import hashlib
import io
import itertools
import json
import math
import os
import pathlib
import random
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import dependencies as D  # noqa: E402


def graph(n, edges, modules=None, about=None):
    names = [f"N.d{i:02d}" for i in range(n)]
    rows = [{"kind": "theorem", "module": (modules or {}).get(i, "M"), "file": "M.lean", "tier": "research", "outside": 0} for i in range(n)]
    out = [{} for _ in range(n)]
    for e in edges:
        out[e[0]][e[1]] = e[2] if len(e) > 2 else 4
    return D.Graph(names, rows, out, about or {"from": "test", "layers": "exact", "units_left_out": {}, "units": 1})


def run(g, *argv):
    """dependencies.py's own answer over a graph made here."""
    was, D.load = D.load, lambda where: g
    out = io.StringIO()
    try:
        with contextlib.redirect_stdout(out):
            D.main(list(argv))
    finally:
        D.load = was
    return json.loads(out.getvalue())


def every_route(adj):
    routes, work = [], [[i] for i in range(len(adj))]
    while work:
        p = work.pop()
        routes.append(p)
        work += [p + [j] for j in adj[p[-1]]]
    return routes


def readings(path, letters, sets, mode):
    """The ways to read the word off a whole route: a choice of increasing places, first and last at the ends."""
    k, n, out = len(letters), len(path), 0
    for at in itertools.combinations(range(n), k):
        if at[0] != 0 or at[-1] != n - 1 or any(path[p] not in sets[x] for p, x in zip(at, letters)):
            continue
        if mode == "contiguous" and n != k:
            continue
        if mode == "stuttering" and any(path[q] not in sets[letters[m]] for m in range(k - 1) for q in range(at[m] + 1, at[m + 1])):
            continue
        out += 1
    return out


def rounds(path, letters, sets, mode):
    """The most letters of the word, come round and round, that this route reads."""
    best = {}
    k, top = len(letters), 0
    for i in path:
        new = {}
        for (got, n) in list(best.items()):
            st = got if got >= 0 else ~got
            if i in sets[letters[(st + 1) % k]]:
                new[(st + 1) % k] = max(new.get((st + 1) % k, 0), n + 1)
            if mode == "gapped" or mode == "stuttering" and i in sets[letters[st]]:
                new[~st] = max(new.get(~st, 0), n)
        if i in sets[letters[0]]:
            new[0] = max(new.get(0, 0), 1)
        best = new
        top = max([top, *(n for s, n in best.items() if s >= 0)])
    return top // k


class AgainstEnumeration(unittest.TestCase):
    def setUp(self):
        self.cases = []
        for seed in range(60):
            r = random.Random(seed)
            n = r.randint(4, 9)
            place = list(range(n))
            r.shuffle(place)
            adj = [[] for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    if r.random() < 0.35:
                        adj[place[i]].append(place[j])
            adj = [sorted(x) for x in adj]
            sets = {k: {i for i in range(n) if r.random() < 0.4} for k in "AB"}
            self.cases.append((adj, sets, every_route(adj), r))

    def test_words(self):
        for adj, sets, routes, _ in self.cases:
            order = D.order_of(adj)
            for word in ("AB", "ABA", "BAB", "ABAB"):
                for mode in ("contiguous", "stuttering", "gapped"):
                    want = sum(readings(p, word, sets, mode) for p in routes)
                    self.assertEqual(D.word_count(adj, order, word, sets, mode), want, (word, mode))
                    path = D.word_route(adj, word, sets, mode)
                    self.assertEqual(path is not None, want > 0)
                    if path:
                        ids = [i for i, _ in path]
                        self.assertIn(ids, routes)
                        self.assertEqual([word[a] for _, a in path if a is not None], list(word))
                        self.assertTrue(all(i in sets[word[a]] for i, a in path if a is not None))
            for mode in ("contiguous", "stuttering", "gapped"):
                most, along = D.most_repeats(adj, order, "AB", sets, mode)
                self.assertEqual(most, max(rounds(p, "AB", sets, mode) for p in routes))
                if along:
                    self.assertIn([i for i, _ in along], routes)

    def test_returns(self):
        for adj, sets, routes, _ in self.cases:
            inside = sets["A"]
            r = D.returns(adj, D.order_of(adj), inside)
            first = [p for p in routes if len(p) > 2 and p[0] in inside and p[-1] in inside and not set(p[1:-1]) & inside]
            self.assertEqual(r["first_returns"], len({(p[0], p[-1]) for p in first}))
            self.assertEqual(len(r["shortest"]), min(map(len, first), default=0))
            self.assertEqual(len(r["longest"]), max(map(len, first), default=0))
            for k in ("shortest", "longest"):
                if first:
                    self.assertIn(r[k], first)
            made = [sum(1 for a, b in zip(p, p[1:]) if a not in inside and b in inside) - (p[0] not in inside and bool(set(p) & inside)) for p in routes]
            self.assertEqual(r["most"], max(made, default=0))

    def test_cuts(self):
        for adj, _, routes, r in self.cases:
            n = len(adj)
            a, b = r.sample(range(n), 2)
            between = [set(p[1:-1]) for p in routes if p[0] == a and p[-1] == b]
            cut, shown = D.smallest_cut(adj, [a], [b])
            if any(not x for x in between):
                self.assertIsNone(cut)
                continue
            want = next(k for k in range(n) if any(all(x & set(c) for x in between) for c in itertools.combinations(range(n), k)))
            self.assertEqual(len(cut), want)
            self.assertTrue(all(x & set(cut) for x in between))
            self.assertEqual(len(shown), want)
            self.assertEqual(len(set().union(*(set(p[1:-1]) for p in shown))) if shown else 0, sum(len(p) - 2 for p in shown))
            self.assertEqual(set(D.passes_all(adj, {a}, {b})), set.intersection(*between) if between else set())
            self.assertEqual(D.count_routes(adj, {a}, {b}), len(between))

    def test_cuts_with_nodes_that_may_not_be_removed(self):
        """34-LAB-CUT-01.  Every directed graph on four nodes, with cycles, each set of kept nodes and several choices of
        ends, against deletion by size.  A route through kept nodes alone is the answer that no set separates; it was
        once met after another route had been found, and then counted as a thousand million routes."""
        def left(adj, gone, start, goal):
            return set(D.reach([[] if i in gone else [j for j in es if j not in gone] for i, es in enumerate(adj)], start - gone)) & goal
        pairs = [(i, j) for i in range(4) for j in range(4) if i != j]
        ends = [({0}, {3}), ({0, 1}, {3}), ({0}, {2, 3}), ({0, 1}, {2, 3}), ({3}, {0})]
        seen = collections.Counter()
        for bits in range(1 << len(pairs)):
            adj = [[] for _ in range(4)]
            for k, (i, j) in enumerate(pairs):
                if bits >> k & 1:
                    adj[i].append(j)
            for start, goal in ends:
                free = sorted(set(range(4)) - start - goal)
                for size in range(len(free) + 1):
                    for keep in map(set, itertools.combinations(free, size)):
                        cut, routes = D.smallest_cut(adj, start, goal, keep)
                        may = sorted(set(free) - keep)
                        want = next((set(c) for k in range(len(may) + 1) for c in itertools.combinations(may, k)
                                     if not left(adj, set(c), start, goal)), None)
                        for r in routes:                    # each is a route of the graph, from one end to the other
                            self.assertTrue(r[0] in start and r[-1] in goal and all(b in adj[a] for a, b in zip(r, r[1:])), (adj, r))
                        if want is None:
                            self.assertIsNone(cut, (adj, start, goal, keep))
                            self.assertTrue(len(routes) == 1 and set(routes[0]) <= start | goal | keep, (adj, routes))
                            seen["none separates"] += 1
                            continue
                        self.assertEqual((len(cut), len(routes)), (len(want), len(want)), (adj, start, goal, keep, cut, routes))
                        self.assertFalse(left(adj, set(cut), start, goal))
                        self.assertTrue(set(cut) <= set(may))
                        inner = [set(r) & set(may) for r in routes]         # they share nothing that may be removed,
                        self.assertEqual(sum(map(len, inner)), len(set().union(*inner)) if inner else 0)
                        self.assertTrue(all(len(x & set(cut)) == 1 for x in inner))      # and each meets the cut once
                        seen["cut" if cut else "no route"] += 1
        self.assertTrue(all(seen[k] > 1000 for k in ("none separates", "cut", "no route")), seen)
        # the reported case, in both orders of the two arms, and the two ends at one node
        for keep, route in (([1], [0, 1, 3]), ([2], [0, 2, 3])):
            self.assertEqual(D.smallest_cut([[1, 2], [3], [3], []], [0], [3], keep), (None, [route]))
        self.assertEqual(D.smallest_cut([[1, 2], [3], [3], []], [0], [3]), ([1, 2], [[0, 1, 3], [0, 2, 3]]))
        self.assertEqual(D.smallest_cut([[1], []], [0, 1], [1]), (None, [[1]]))

    def test_joint(self):
        for seed, (adj, _, routes, rng) in enumerate(self.cases):
            g = graph(len(adj), [(i, j) for i, es in enumerate(adj) for j in es])
            rests = {i: {p[0] for p in routes if p[-1] == i} for i in range(len(adj))}           # with itself
            factors = rng.sample(range(len(adj)), rng.choice((2, 2, 3)))
            members = set.intersection(*(rests[f] for f in factors))
            least = {m for m in members if not any(p[0] == m and p[-1] in members and len(p) > 1 for p in routes)}
            got = run(g, "joint", *(g.names[f] for f in factors), "--limit", "1000", "--minimal", "1000")
            self.assertEqual(got["together"], len(members), seed)
            self.assertEqual(got["on_it_and_not_on_all"], {g.names[f]: len(rests[f] - members) for f in factors}, seed)
            self.assertEqual(got["alone"], {g.names[f]: len(rests[f] - set().union(*(rests[x] for x in factors if x != f))) for f in factors}, seed)
            if not members:
                self.assertIn("nothing", got)
                continue
            self.assertEqual({x["name"] for x in got["items"]}, {g.names[m] for m in members}, seed)
            self.assertEqual({x["name"] for x in got["minimal"]}, {g.names[m] for m in least}, seed)
            for x in got["minimal"]:
                m = g.at[x["name"]]
                self.assertEqual(x["carries"], len(rests[m]), seed)
                for f in factors:
                    if f != m:
                        past = {p[0] for p in routes if p[-1] == f and m not in p} & rests[m] - {m}
                        self.assertEqual(x["of_those_reach_a_factor_without_it"][g.names[f]], len(past), seed)
            same = [g.names[m] for m in least if rests[m] == members]
            self.assertEqual(got["one_declaration_with_exactly_these_users"], same[0] if same else None, seed)

    def test_gates(self):
        for seed, (adj, _, routes, rng) in enumerate(self.cases):
            g = graph(len(adj), [(i, j) for i, es in enumerate(adj) for j in es])
            for goal in rng.sample(range(len(adj)), 3):
                ways = {}
                for p in routes:
                    if p[-1] == goal and len(p) > 1:
                        ways.setdefault(p[0], []).append(set(p[1:-1]))
                on_all = {v: set.intersection(*ps) for v, ps in ways.items()}       # what every route of v passes
                got = run(g, "gates", g.names[goal], "--limit", "1000")
                self.assertEqual(got["users"], len(ways), seed)
                carried = {c: sum(1 for v in on_all if c in on_all[v]) for c in range(len(adj))}
                self.assertEqual({x["name"]: x["carries"] for x in got["items"]}, {g.names[c]: n for c, n in carried.items() if n}, seed)
                self.assertEqual(got["with_a_gate"], sum(1 for v in on_all if on_all[v]), seed)
                for x in got["items"]:
                    c = g.at[x["name"]]
                    if "and_by_no_other_route" in x:
                        self.assertEqual(x["and_by_no_other_route"], ways[c] == [set()], seed)
                for v in rng.sample(sorted(ways), min(4, len(ways))):
                    one = run(g, "gates", g.names[goal], "--of", g.names[v])
                    chain = [g.at[x["name"]] for x in one["every_route_passes"]]
                    self.assertEqual(set(chain), on_all[v], seed)
                    for near, far in zip(chain, chain[1:]):                          # nearest first: the next is on every route of this one
                        self.assertIn(far, on_all[near], seed)
                    self.assertEqual(one["uses_it_directly"], set() in ways[v], seed)
                rest = sorted(set(range(len(adj))) - set(ways) - {goal})
                if rest:
                    self.assertFalse(run(g, "gates", g.names[goal], "--of", g.names[rest[0]])["rests_on_it"])

    def test_gates_where_declarations_refer_to_each_other(self):
        rng = random.Random(7)
        for seed in range(40):
            n = rng.randint(4, 9)
            edges = {(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < .28}
            g = graph(n, sorted(edges))
            adj, users = g.view(), g.view(reverse=True)
            goal = rng.randrange(n)
            gate, order = D.gates(adj, users, goal)
            cone = set(D.reach(users, [goal])) - {goal}
            self.assertEqual(set(order), cone | {goal}, seed)
            for v in cone:
                want = {c for c in cone if c != v and v not in D.around(users, goal, c)}
                chain, i = set(), gate[v]
                while i != goal:
                    chain.add(i)
                    i = gate[i]
                self.assertEqual(chain, want, (seed, v))

    def test_corner_and_exchange(self):
        some = 0
        for seed, (adj, _, routes, rng) in enumerate(self.cases):
            g = graph(len(adj), [(i, j) for i, es in enumerate(adj) for j in es])
            n = len(adj)
            anc = [{p[-1] for p in routes if p[0] == i and len(p) > 1} for i in range(n)]       # what each rests on
            bits, pos, at = D.ancestry(adj)
            self.assertEqual([set(D.members(b, at)) for b in bits], anc, seed)
            a, b, c = rng.sample(range(n), 3)
            got = run(g, "corner", g.names[a], g.names[b], g.names[c], "--limit", "1000", "--show", "1000", "--near", "1000")
            twice, below = anc[b] & anc[c] - anc[a], anc[a] - anc[b] - anc[c]
            self.assertEqual((got["exact"], set(got["gained_twice"]["names"]), set(got["lost_twice"]["names"])),
                             (not twice and not below, {g.names[i] for i in twice}, {g.names[i] for i in below}), seed)
            if twice or below:
                self.assertIn("refused", got)
                got = run(g, "corner", g.names[a], g.names[b], g.names[c], "--clamp", "--limit", "1000", "--show", "1000", "--near", "1000")
                self.assertTrue(got["clamped"])
            S = {x for x in range(n) if (x in anc[b]) + (x in anc[c]) - (x in anc[a]) >= 1}
            self.assertEqual(set(got["items"]), {g.names[i] for i in S}, seed)
            outside = set().union(*(anc[x] for x in S)) - S if S else set()
            self.assertEqual((got["closed"], set(got["not_closed"]["names_outside"])), (not outside, {g.names[i] for i in outside}), seed)
            top = {x for x in S if not any(x in anc[y] for y in S)}
            self.assertEqual({x["name"] for x in got["nearest_prerequisites"]}, {g.names[i] for i in top}, seed)
            self.assertEqual({x["name"] for x in got["declarations_resting_on_exactly_this"]}, {g.names[i] for i in range(n) if anc[i] == S}, seed)
            self.assertEqual({(x["name"], x["lacks"], x["has_more"]) for x in got["nearest"]},
                             {(g.names[i], len(S - anc[i]), len(anc[i] - S)) for i in range(n) if anc[i] != S}, seed)
            d = rng.randrange(n)
            chk = run(g, "corner", g.names[a], g.names[b], g.names[c], "--clamp", "--check", g.names[d], "--show", "1000")["check"]
            self.assertEqual((chk["is_the_corner"], set(chk["lacks"]), set(chk["has_more"])),
                             (anc[d] == S, {g.names[i] for i in S - anc[d]}, {g.names[i] for i in anc[d] - S}), seed)
            # exchange: every c that the difference applies to, by the definition
            if anc[a] == anc[b]:
                with self.assertRaises(D.Refused):
                    run(g, "exchange", g.names[a], g.names[b])
                continue
            gain, loss = anc[b] - anc[a], anc[a] - anc[b]
            filled, vacant, unclosed = {}, set(), 0
            for c in range(n):
                if c in (a, b) or anc[c] & gain or not loss <= anc[c] or anc[c] == anc[a]:
                    continue
                T = anc[c] - loss | gain
                if any(not anc[x] <= T for x in T):
                    unclosed += 1
                    continue
                ds = {d for d in range(n) if anc[d] == T and d != c}
                if ds:
                    filled[c] = ds
                else:
                    vacant.add(c)
            got = run(g, "exchange", g.names[a], g.names[b], "--limit", "1000")
            self.assertEqual((got["with_a_fourth_corner"], got["without_one"], got["where_the_result_could_not_be_all_something_rests_on"]),
                             (len(filled), len(vacant), unclosed), seed)
            self.assertEqual({r["c"]: set(r["d"]) for r in got["items"]}, {g.names[c]: {g.names[d] for d in ds} for c, ds in filled.items()}, seed)
            got = run(g, "exchange", g.names[a], g.names[b], "--vacant", "--limit", "1000")
            self.assertEqual({r["c"] for r in got["items"]}, {g.names[c] for c in vacant}, seed)
            some += bool(filled) + 2 * bool(vacant) + 4 * bool(unclosed)
        self.assertTrue(some)

    def test_ancestry_where_declarations_refer_to_each_other(self):
        rng = random.Random(11)
        for seed in range(30):
            n = rng.randint(3, 9)
            edges = {(i, j) for i in range(n) for j in range(n) if rng.random() < .25}
            adj = [sorted(j for i2, j in edges if i2 == i) for i in range(n)]
            bits, pos, at = D.ancestry(adj)
            for i in range(n):
                want = set()
                work = list(adj[i])
                while work:
                    j = work.pop()
                    if j not in want:
                        want.add(j)
                        work += adj[j]
                self.assertEqual(set(D.members(bits[i], at)), want, (seed, i))
                # the nearest members of what it rests on: together they give all of it, none can be left out,
                # and the ones each stands for rest on it and it on them
                top, gives, mates = D.tops(bits, pos, at, bits[i])
                self.assertTrue(gives, (seed, i))
                given = lambda xs: set().union(*({x} | set(D.members(bits[x], at)) for x in xs)) if xs else set()
                self.assertEqual(given(top), want, (seed, i))
                for x in top:
                    self.assertNotEqual(given([y for y in top if y != x]), want, (seed, i, x))
                    for y in mates.get(x, ()):
                        self.assertTrue(bits[x] >> pos[y] & 1 and bits[y] >> pos[x] & 1, (seed, i, x, y))

    def test_counts(self):
        for seed, (adj, _, routes, rng) in enumerate(self.cases):
            g = graph(len(adj), [(i, j) for i, es in enumerate(adj) for j in es])
            v, w = rng.sample(range(len(adj)), 2)
            e = collections.Counter(p[-1] for p in routes if p[0] == v and len(p) > 1)
            f = collections.Counter(p[-1] for p in routes if p[0] == w and len(p) > 1)
            got = run(g, "counts", g.names[v], "--with", g.names[w], "--limit", "1000")
            self.assertEqual({r["name"]: (r["routes"], r["there"]) for r in got["items"]}, {g.names[i]: (n, f.get(i, 0)) for i, n in e.items()}, seed)
            self.assertEqual((got["rests_on"], got["counted"], got["not_defined"], got["routes"], got["squares"]),
                             (len(e), len(e), 0, sum(e.values()), sum(n * n for n in e.values())), seed)
            x = got["with"]
            self.assertEqual((x["inner_product"], x["smaller_counts"], x["larger_counts"], x["more_here"], x["more_there"], x["both_rest_on"]),
                             (sum(e[i] * f[i] for i in e), sum((e & f).values()), sum((e | f).values()), sum((e - f).values()),
                              sum((f - e).values()), len(e.keys() & f.keys())), seed)
            self.assertEqual(sum(got["by_count"].values()), len(e), seed)
            self.assertEqual(got["with_at_least"], {str(k): m for k in (1, 2, 3, 5, 10, 20, 50, 100) if (m := sum(1 for c in e.values() if c >= k))}, seed)
            self.assertEqual({r["name"] for r in run(g, "counts", g.names[v], "--min", "2", "--limit", "1000")["items"]},
                             {g.names[i] for i, c in e.items() if c >= 2}, seed)
            self.assertEqual(run(g, "counts", g.names[v], "--inclusive")["routes"], sum(e.values()) + 1, seed)

    def test_the_first_step_alone_or_every_step_in_a_layer(self):
        some = 0
        for seed, (adj, _, routes, rng) in enumerate(self.cases):
            layer = {(i, j): rng.choice((1, 2, 4, 1 | 4, 2 | 4)) for i, es in enumerate(adj) for j in es}
            g = graph(len(adj), [(i, j, b) for (i, j), b in layer.items()])
            v = rng.randrange(len(adj))
            mine = [p for p in routes if p[0] == v and len(p) > 1]
            first = collections.Counter(p[-1] for p in mine if layer[p[0], p[1]] & 1)                      # the first step in the statement
            every = collections.Counter(p[-1] for p in mine if all(layer[x, y] & 1 for x, y in zip(p, p[1:])))
            whole = collections.Counter(p[-1] for p in mine)                                               # a pair in two layers is one step
            got = lambda *more: {r["name"]: r["routes"] for r in run(g, "counts", g.names[v], "--limit", "1000", *more)["items"]}
            self.assertEqual(got("--first", "statement"), {g.names[i]: c for i, c in first.items()}, seed)
            self.assertEqual(got("--layers", "statement"), {g.names[i]: c for i, c in every.items()}, seed)
            self.assertEqual(got(), {g.names[i]: c for i, c in whole.items()}, seed)
            some += first != every
            # the same as bans: barred by at least k routes to t, with and without the first step named
            t, k = rng.randrange(len(adj)), rng.choice((1, 2, 3))
            to_t = collections.Counter(p[0] for p in routes if p[-1] == t)                                 # with the route of no steps
            to_t_first = collections.Counter(p[0] for p in routes if p[-1] == t and len(p) > 1 and layer[p[0], p[1]] & 1)
            to_t_first[t] = 1
            res = run(g, "respond", "--ban", json.dumps({"to": g.names[t], "routes": k}),
                      "--ban", json.dumps({"to": g.names[t], "routes": k, "first": "statement"}))
            self.assertEqual([b["bars"] for b in res["bans"]], [sum(1 for c in to_t.values() if c >= k), sum(1 for c in to_t_first.values() if c >= k)], seed)
            self.assertFalse(any("not_known" in b for b in res["bans"]), seed)
        self.assertTrue(some)

    def test_a_number_of_routes_that_is_not_defined_is_not_read_as_too_few(self):
        # 0 -> 1 -> 2 -> 1 (1 and 2 refer to each other), 2 -> 3; 4 -> 3 twice over (by 5 and by 6); 7 -> 4; 8 -> 8 is elsewhere
        g = graph(9, [(0, 1), (1, 2), (2, 1), (2, 3), (4, 5), (4, 6), (5, 3), (6, 3), (7, 4), (8, 8)])
        two = run(g, "respond", "--ban", json.dumps({"to": "N.d03", "routes": 2}), "--limit", "100")
        self.assertEqual(two["bans"], [{"ban": "2 routes to N.d03", "bars": 2, "not_known": 3}])               # 4 and 7; 0, 1 and 2 not known
        self.assertEqual({tuple(r["first"]): (r["barred_by_count"], "not_known_for" in r) for r in two["items"]},
                         {("N.d04", "N.d07"): (1, False), ("N.d00", "N.d01", "N.d02"): (0, True), ("N.d03", "N.d05", "N.d06"): (0, False)})
        one = run(g, "respond", "--ban", json.dumps({"to": "N.d03", "routes": 1}))                              # resting on it at all is known
        self.assertEqual(one["bans"], [{"ban": "1 route to N.d03", "bars": 8}])
        self.assertEqual(one["bans"][0]["bars"], run(g, "respond", "--ban", "N.d03")["bans"][0]["bars"])
        for bad in ({"to": "N.d03"}, {"to": "N.d03", "routes": 0}, {"to": "N.d03", "routes": 2, "first": "middle"}, {"routes": 2}):
            with self.assertRaises(D.Refused):
                run(g, "respond", "--ban", json.dumps(bad))

    def test_counts_do_not_count_through_declarations_that_refer_to_each_other(self):
        # 0 -> 1 -> 2 -> 1 (1 and 2 refer to each other), 2 -> 3, 0 -> 4, 4 -> 5, 0 -> 5
        g = graph(6, [(0, 1), (1, 2), (2, 1), (2, 3), (0, 4), (4, 5), (0, 5)])
        got = run(g, "counts", "N.d00")
        self.assertEqual({r["name"]: r["routes"] for r in got["items"]}, {"N.d04": 1, "N.d05": 2})
        self.assertEqual((got["rests_on"], got["counted"], got["not_defined_names"]), (5, 2, ["N.d01", "N.d02", "N.d03"]))
        self.assertEqual(run(g, "counts", "N.d01")["not_defined"], 3)                # itself, 2 and 3

    def test_a_count_one_side_lacks_is_compared_on_neither(self):
        """34-V8(3).  A -> T; B -> T, B -> C, C and D refer to each other, D -> T.  B has no count for T, which is not a count of 0."""
        g = graph(5, [(0, 4), (1, 4), (1, 2), (2, 3), (3, 2), (3, 4)])
        got = run(g, "counts", "N.d00", "--with", "N.d01")
        w = got["with"]
        self.assertEqual((w["not_compared"], w["not_compared_names"], w["more_here"], w["more_there"], w["both_rest_on"], w["either_rests_on"]),
                         (3, ["N.d02", "N.d03", "N.d04"], 0, 0, 0, 0))
        self.assertEqual([(r["name"], r["routes"], r["there"]) for r in got["items"]], [("N.d04", 1, "not defined")])
        back = run(g, "counts", "N.d01", "--with", "N.d00")["with"]
        self.assertEqual((back["not_compared"], back["more_here"], back["more_there"]), (3, 0, 0))
        # and where both have their counts the comparison is what it was: 0 -> 1, 0 -> 2, 1 -> 2 against 1 -> 2
        g = graph(3, [(0, 1), (0, 2), (1, 2)])
        w = run(g, "counts", "N.d00", "--with", "N.d01")["with"]
        self.assertEqual((w["not_compared"], w["both_rest_on"], w["more_here"], w["more_there"], w["inner_product"]), (0, 1, 2, 0, 2))

    def test_a_first_step_is_taken_once_though_a_route_comes_back(self):
        """34-V8(4).  A -> B in a statement; B -> A, A -> X, X -> T in bodies.  One route with a first step in a statement and
        later steps in bodies leads to each of B, A, X and T; with any later step the four refer to each other."""
        g = graph(4, [(0, 1, 1), (1, 0, 2), (0, 2, 2), (2, 3, 2)])
        got = run(g, "counts", "N.d00", "--first", "statement", "--layers", "body")
        self.assertEqual(({r["name"]: r["routes"] for r in got["items"]}, got["rests_on"], got["not_defined"], got["routes"]),
                         ({"N.d00": 1, "N.d01": 1, "N.d02": 1, "N.d03": 1}, 3, 0, 4))
        got = run(g, "counts", "N.d00", "--first", "statement")
        self.assertEqual((got["counted"], got["not_defined_names"]), (0, ["N.d00", "N.d01", "N.d02", "N.d03"]))
        # every such route written out, over small graphs with both layers on their edges
        rng = random.Random(8)
        for _ in range(400):
            n = rng.randrange(2, 6)
            edges = [(i, j, rng.choice((1, 2, 3))) for i in range(n) for j in range(n) if i != j and rng.random() < 0.3]
            later = [[j for a, j, b in edges if a == i and b & 2] for i in range(n)]
            first = [j for a, j, b in edges if a == 0 and b & 1]

            def under(v):                         # v and all that a route of later steps reaches from it
                seen, todo = [v], [v]
                while todo:
                    for j in later[todo.pop()]:
                        if j not in seen:
                            seen.append(j)
                            todo.append(j)
                return seen
            below = {i for f in first for i in under(f)}
            turning = {c for c in below if any(c in under(j) for j in later[c])}
            bad = {i for c in turning for i in under(c)}
            want = collections.Counter()

            def walk(i):                          # routes to a declaration with a count pass none without one
                if i not in bad:
                    want[i] += 1
                    for j in later[i]:
                        walk(j)
            for f in first:
                walk(f)
            g = graph(n, edges)
            got = run(g, "counts", "N.d00", "--first", "statement", "--layers", "body", "--limit", "1000", "--show", "1000")
            self.assertEqual(set(got["not_defined_names"]), {g.names[i] for i in bad}, edges)
            self.assertEqual({r["name"]: r["routes"] for r in got["items"]}, {g.names[i]: k for i, k in want.items()}, edges)

    def test_a_ban_on_routes_is_a_number_and_named_layers(self):
        """34-V40.  `true` is not a number of routes, and an empty list of layers is not "any layer"."""
        g = graph(3, [(0, 1, 1), (1, 2, 1)])                 # both references are in statements
        for bad in ('{"to": "N.d02", "routes": true}', '{"to": "N.d02", "routes": 1.0}', '{"to": "N.d02", "routes": 0}',
                    '{"to": "N.d02", "routes": 1, "first": []}', '{"to": "N.d02", "routes": 1, "first": ""}',
                    '{"to": "N.d02", "routes": 1, "first": null}', '{"to": "N.d02", "routes": 1, "first": ["nowhere"]}'):
            with self.assertRaises(D.Refused, msg=bad):
                run(g, "respond", "--ban", bad)
        for good, bars in (('{"to": "N.d02", "routes": 1}', 3), ('{"to": "N.d02", "routes": 1, "first": "statement"}', 3),
                           ('{"to": "N.d02", "routes": 1, "first": ["statement", "body"]}', 3), ('{"to": "N.d02", "routes": 1, "first": "proof"}', 1),
                           ('{"to": "N.d02", "routes": 2}', 0)):
            self.assertEqual(run(g, "respond", "--ban", good)["bans"][0]["bars"], bars, good)

    def test_respond(self):
        for seed, (adj, _, routes, rng) in enumerate(self.cases):
            g = graph(len(adj), [(i, j) for i, es in enumerate(adj) for j in es])
            n = len(adj)
            on = [{p[-1] for p in routes if p[0] == i} | {i} for i in range(n)]            # with itself
            singles = rng.sample(range(n), min(3, n))
            pair, both = rng.sample(range(n), 2), rng.sample(range(n), 2)
            spec = [g.names[i] for i in singles] + [{"any": [g.names[i] for i in pair]}, {"all": [g.names[i] for i in both]}]
            with tempfile.TemporaryDirectory() as d:
                path = pathlib.Path(d) / "bans.json"
                path.write_text(json.dumps(spec))
                v = rng.randrange(n)
                got = run(g, "respond", "--bans", str(path), "--class-of", g.names[v], "--limit", "1000", "--show", "1000", "--candidates", "1000")
            answer = lambda i: (tuple(b in on[i] for b in singles), bool(on[i] & set(pair)), set(both) <= on[i])
            classes = collections.defaultdict(set)
            for i in range(n):
                classes[answer(i)].add(i)
            self.assertEqual([b["bars"] for b in got["bans"]],
                             [sum(1 for i in range(n) if b in on[i]) for b in singles] +
                             [sum(1 for i in range(n) if on[i] & set(pair)), sum(1 for i in range(n) if set(both) <= on[i])], seed)
            self.assertEqual((got["classes"], sorted(r["size"] for r in got["items"])), (len(classes), sorted(map(len, classes.values()))), seed)
            mine = classes[answer(v)]
            c = got["class_of"]
            self.assertEqual(set(c["members"]), {g.names[i] for i in mine}, seed)
            splits = {b: sum(1 for i in mine if b in on[i]) for b in range(n)}
            self.assertEqual({x["ban"]: (x["bars"], x["leaves"]) for x in c["best"]},
                             {g.names[b]: (k, len(mine) - k) for b, k in splits.items() if 0 < k < len(mine)}, seed)
            self.assertEqual([x["bits"] for x in c["best"]], sorted((x["bits"] for x in c["best"]), reverse=True), seed)
            self.assertAlmostEqual(got["bits_told"], math.log2(n) - sum(len(x) * math.log2(len(x)) for x in classes.values()) / n, places=3)
            drawn = run(g, "respond", "--draw", "4", "--seed", "3")
            again = run(g, "respond", "--draw", "4", "--seed", "3")
            self.assertEqual((drawn["bans"], drawn["classes"]), (again["bans"], again["classes"]), seed)

    def test_dealt_labels_keep_their_sizes_and_overlaps(self):
        for adj, sets, _, r in self.cases[:20]:
            g = graph(len(adj), [(i, j) for i, es in enumerate(adj) for j in es])
            for how in ("declaration", "level"):
                new = D.dealt(g, adj, sets, how, r)
                self.assertEqual({k: len(v) for k, v in new.items()}, {k: len(v) for k, v in sets.items()})
                self.assertEqual(len(new["A"] & new["B"]), len(sets["A"] & sets["B"]))


class Distinctions(unittest.TestCase):
    def run_it(self, g, *argv):
        with tempfile.TemporaryDirectory() as td:
            labels = pathlib.Path(td) / "labels.json"
            labels.write_text(json.dumps(self.labels))
            was, D.load = D.load, lambda where: g
            out = io.StringIO()
            try:
                with contextlib.redirect_stdout(out):
                    D.main([str(labels) if x == "LABELS" else x for x in argv])
            finally:
                D.load = was
            return json.loads(out.getvalue())

    def test_a_diagram_can_show_a_return_that_no_route_makes(self):
        self.labels = {"A": ["N.d00", "N.d03"], "B": ["N.d01", "N.d02"]}
        g = graph(4, [(0, 1), (2, 3)])                       # A -> B and B -> A, by different declarations of B
        r = self.run_it(g, "word", "--labels", "LABELS", "A B A")
        got = r["by_layers"]["statement+body+proof"]
        self.assertTrue(got["projected"]["realized"])
        self.assertFalse(any(got[m]["realized"] for m in ("contiguous", "stuttering", "gapped")))
        self.assertIn("no route", r["note"])
        g = graph(4, [(0, 1), (1, 2), (2, 3)])               # joined inside B: a stuttering route, not a contiguous one
        got = self.run_it(g, "word", "--labels", "LABELS", "A B A")["by_layers"]["statement+body+proof"]
        self.assertEqual([got[m]["realized"] for m in ("contiguous", "stuttering", "gapped")], [False, True, True])

    def test_a_word_that_rests_on_a_declaration_bearing_two_labels_says_so(self):
        self.labels = {"A": ["N.d00", "N.d01", "N.d02"], "B": ["N.d01"]}
        got = self.run_it(graph(3, [(0, 1), (1, 2)]), "word", "--labels", "LABELS", "A", "B", "A")["by_layers"]["statement+body+proof"]
        self.assertTrue(got["contiguous"]["realized"])
        self.assertFalse(got["without_declarations_bearing_two_of_these_labels"]["contiguous"])

    def test_layers_are_asked_apart(self):
        self.labels = {"A": ["N.d00", "N.d02"], "B": ["N.d01"]}
        r = self.run_it(graph(3, [(0, 1, 1), (1, 2, 4)]), "word", "--labels", "LABELS", "A B A")["by_layers"]
        self.assertEqual({k: v["contiguous"]["realized"] for k, v in r.items()},
                         {"statement+body+proof": True, "statement": False, "body": False, "proof": False})

    def test_nothing_is_told_from_not_read(self):
        self.labels = {}
        whole = graph(3, [(0, 1, 4 * D.VIA)])
        r = self.run_it(whole, "uses", "N.d02")
        self.assertTrue(r["complete"])
        self.assertEqual(r["nothing"], "nothing in this population does")
        r = self.run_it(whole, "uses", "N.d00", "--direct-only")
        self.assertIn("generated parts", r["nothing"])
        self.assertEqual(self.run_it(whole, "uses", "N.d00")["items"][0]["via"], ["proof"])
        part = graph(3, [], about={"from": "test", "layers": "exact", "units": 2, "units_left_out": {"research:X": "failed"}})
        r = self.run_it(part, "used-by", "N.d02")
        self.assertFalse(r["complete"])
        self.assertIn("not complete", r["nothing"])
        with self.assertRaises(SystemExit) as e:
            self.run_it(whole, "uses", "N.unheard")
        self.assertIn("does not hold it", str(e.exception))

    def test_pages_join_to_the_whole(self):
        self.labels = {}
        g = graph(9, [(i, 8) for i in range(8)])
        got, at = [], 0
        while at is not None:
            r = self.run_it(g, "used-by", "N.d08", "--limit", "3", "--offset", str(at))
            got += [x["name"] for x in r["items"]]
            at = r["next_offset"]
        self.assertEqual(got, [f"N.d{i:02d}" for i in range(8)])

    def test_a_cycle_is_named_and_left_out_of_counts(self):
        adj, dropped = D.acyclic([[1], [0, 2], []])
        self.assertEqual((adj, sorted(dropped)), ([[], [2], []], [(0, 1), (1, 0)]))

    def test_selectors_that_match_nothing_are_reported(self):
        _, about = D.labels_of(graph(2, []), {"A": ["N", "No.Such"]})
        self.assertEqual(about["selectors_matching_nothing"], ["A: No.Such"])
        self.assertEqual(about["sizes"], {"A": 2})


class Dump(unittest.TestCase):
    def test_a_part_realized_in_another_module_belongs_to_what_it_unfolds(self):
        """`g` in module B unfolds `f` of module A by `f.eq_1`, which Lean realized in B."""
        t = lambda *c: {"d": "s", "c": list(c), "n": len(c)}  # noqa: E731
        row = lambda name, kind="theorem", uses=(), parent=None: {  # noqa: E731
            "name": name, "kind": kind, "type": t(), "value": t(*uses), "own": {"kind": "generated", "parent": parent} if parent else {"kind": "authored"}}
        unit = lambda name, imports=(): {"file": name + ".lean", "tier": "research", "module": name, "state": "ok", "imports": list(imports),  # noqa: E731
                                         "dump": name + ".jsonl"}
        rows = {"research:A": [row("f", "definition"), row("k", "definition")],
                "research:B": [row("f.eq_1", uses=["f", "k"], parent="f"), row("g", uses=["f.eq_1", "Nat.add"]),
                               row("lost.eq_1", uses=["k"], parent="lost"), row("h", uses=["lost.eq_1"])]}
        with tempfile.TemporaryDirectory() as td:
            dump = pathlib.Path(td)
            for u, rs in rows.items():
                (dump / (u.split(":")[1] + ".jsonl")).write_text("".join(json.dumps({**r, "module": u.split(":")[1]}) + "\n" for r in rs))
            (dump / "INDEX.json").write_text(json.dumps({"schema": "CASCADE-CONSOLIDATION-DUMP-1", "foundation": "F",
                                                         "units": {"research:A": unit("A"), "research:B": unit("B", ["research:A"])}}))
            g = D.read_dump(dump)
        said = {n: {g.names[j]: b for j, b in g.out[g.at[n]].items()} for n in g.names}
        # what `f.eq_1` names is `f`'s, in the layer of f's body and through a generated part, though it stands in B;
        # what `lost.eq_1` names is nobody's, and it is counted
        self.assertEqual(said, {"f": {"k": D.BIT["body"] * D.VIA}, "g": {"f": D.BIT["proof"]}, "h": {}, "k": {}})
        self.assertEqual(g.about["generated_parts_without_an_owner"], {"research": 1})
        self.assertEqual([(r["module"], r["file"], r["outside"]) for r in g.rows], [("A", "A.lean", 0)] * 2 + [("B", "B.lean", 1), ("B", "B.lean", 0)])


class Gates(unittest.TestCase):
    def test_a_gate_carries_what_reaches_only_through_it(self):
        # 0 is the goal; 1 uses it in its proof and by no other route; 2 and 3 reach it only through 1; 4 has two routes
        g = graph(6, [(1, 0, 4), (2, 1, 1), (3, 2, 4), (4, 1, 4), (4, 0, 1), (5, 4, 4)])
        got = run(g, "gates", "N.d00")
        self.assertEqual((got["users"], got["with_a_gate"], got["gates_carrying_at_least"]), (5, 3, {"1": 3, "2": 1}))
        first = got["items"][0]
        self.assertEqual((first["name"], first["carries"], first["uses_it_directly"], first["and_by_no_other_route"]),
                         ("N.d01", 2, {"layers": ["proof"]}, True))
        self.assertEqual([x["name"] for x in run(g, "gates", "N.d00", "--of", "N.d03")["every_route_passes"]], ["N.d02", "N.d01"])
        self.assertEqual(run(g, "gates", "N.d00", "--of", "N.d05")["every_route_passes"], [{"name": "N.d04", "kind": "theorem", "module": "M", "tier": "research"}])
        two = run(g, "gates", "N.d00", "--of", "N.d04")                 # it uses the goal directly and also through 1
        self.assertEqual((two["every_route_passes"], two["uses_it_directly"], two["and_by_no_other_route"]), ([], True, False))
        one = run(g, "gates", "N.d00", "--of", "N.d01")                 # one direct use and nothing else: no two routes
        self.assertEqual((one["every_route_passes"], one["uses_it_directly"], one["and_by_no_other_route"]), ([], True, True))
        self.assertNotIn("and_by_no_other_route", run(g, "gates", "N.d00", "--of", "N.d03"))
        self.assertEqual([x["name"] for x in run(g, "gates", "N.d00", "--min", "2")["items"]], ["N.d01"])
        self.assertEqual([x["name"] for x in run(g, "gates", "N.d00", "--max", "1")["items"]], ["N.d02", "N.d04"])
        # in the statement layer alone 1 does not use the goal: only 4 does
        self.assertEqual(run(g, "gates", "N.d00", "--layers", "statement")["users"], 1)


class Corner(unittest.TestCase):
    # a square: 0 and 1 are two ingredients; 2 rests on neither, 3 on 0, 4 on 1, 5 on both; 6 is beside 2 (rests on 7), 8 rests on 7 and 0
    G = [(3, 0), (4, 1), (5, 0), (5, 1), (6, 7), (8, 7), (8, 0), (9, 7), (9, 1)]

    def test_the_fourth_corner_of_a_square(self):
        g = graph(10, self.G)
        got = run(g, "corner", "N.d02", "N.d03", "N.d04", "--check", "N.d05")
        self.assertEqual((got["exact"], got["support"], got["closed"], got["items"]), (True, 2, True, ["N.d00", "N.d01"]))
        self.assertEqual([x["name"] for x in got["declarations_resting_on_exactly_this"]], ["N.d05"])
        self.assertTrue(got["check"]["is_the_corner"])
        self.assertEqual([x["name"] for x in got["nearest_prerequisites"]], ["N.d00", "N.d01"])
        # what both gain would count twice: 5 + 5' is not a set
        got = run(g, "corner", "N.d02", "N.d03", "N.d08")
        self.assertEqual((got["exact"], got["gained_twice"]["names"]), (False, ["N.d00"]))
        self.assertIn("refused", got)

    def test_the_same_exchange_elsewhere_and_where_it_is_missing(self):
        g = graph(11, self.G + [(10, 3)])
        got = run(g, "exchange", "N.d02", "N.d03")                      # gaining 0
        self.assertEqual((got["gained"], got["lost"]), (["N.d00"], []))
        self.assertEqual({r["c"]: r["d"] for r in got["items"]}, {"N.d04": ["N.d05"], "N.d06": ["N.d08"]})
        vac = run(g, "exchange", "N.d02", "N.d03", "--vacant")
        # 9 rests on 7 and 1, and nothing rests on 7, 1 and 0.  0, 1 and 7 rest on nothing, as A does: they are left out
        self.assertEqual({r["c"]: r["nearest_prerequisites"] for r in vac["items"]}, {"N.d09": ["N.d00", "N.d01", "N.d07"]})
        self.assertEqual((vac["left_out_resting_on_exactly_what_a_does"], vac["without_one"], vac["with_a_fourth_corner"]), (3, 1, 2))
        # 10 rests on 3 and so on 0, which is gained: the exchange does not apply to it
        self.assertEqual(vac["places"], 3)
        self.assertEqual([(r["nearest_prerequisites_count"], r["they_and_what_they_rest_on_are_all_of_it"], "not_all_listed" in r) for r in vac["items"]],
                         [(3, True, False)])
        self.assertTrue(run(g, "exchange", "N.d02", "N.d03", "--vacant", "--show", "2")["items"][0]["not_all_listed"])

    def test_two_that_rest_on_each_other_are_one_prerequisite(self):
        # 1 and 2 refer to each other; 3 rests on 0.  From 0 to 1 the gain is 1 and 2, and at 3 nothing rests on 0, 1 and 2.
        g = graph(4, [(1, 2), (2, 1), (3, 0)])
        row, = run(g, "exchange", "N.d00", "N.d01", "--vacant")["items"]
        self.assertEqual((row["c"], row["would_rest_on"], row["nearest_prerequisites"], row["nearest_prerequisites_count"]), ("N.d03", 3, ["N.d00", "N.d01"], 2))
        self.assertEqual((row["they_and_what_they_rest_on_are_all_of_it"], row["each_stands_for_others_that_rest_on_each_other"]), (True, 1))
        got = run(g, "corner", "N.d00", "N.d01", "N.d03")
        self.assertEqual(got["nearest_prerequisites"][1]["stands_for"], ["N.d02"])
        self.assertTrue(got["they_and_what_they_rest_on_are_all_of_it"])


class JointWhereDeclarationsReferToEachOther(unittest.TestCase):
    def test_two_that_prove_each_other(self):
        # 0 and 1 use each other in their proofs; 2 uses both
        g = graph(4, [(0, 1, 4), (1, 0, 4), (2, 0), (2, 1), (3, 2)])
        got = run(g, "joint", "N.d00", "N.d01")
        self.assertEqual((got["together"], got["minimal_members"]), (4, 2))
        self.assertEqual({x["name"]: x["rests_on_and_is_rested_on_by"] for x in got["minimal"]}, {"N.d00": ["N.d01"], "N.d01": ["N.d00"]})
        self.assertEqual({x["carries"] for x in got["minimal"]}, {4})
        self.assertIn(got["one_declaration_with_exactly_these_users"], ("N.d00", "N.d01"))

    def test_minimal_members_by_their_definition(self):
        rng = random.Random(5)
        blocks = 0
        for seed in range(60):
            n = rng.randint(4, 9)
            edges = sorted({(i, j) for i in range(n) for j in range(n) if i != j and rng.random() < .3})
            g = graph(n, edges)
            adj, users = g.view(), g.view(reverse=True)
            on = [set(D.reach(adj, [i])) for i in range(n)]                                  # with itself
            factors = rng.sample(range(n), 2)
            members = {v for v in range(n) if all(f in on[v] for f in factors)}
            least = {m for m in members if all(m in on[j] for j in members if j in on[m])}
            got = run(g, "joint", *(g.names[f] for f in factors), "--minimal", "1000", "--limit", "1000")
            self.assertEqual(got["together"], len(members), seed)
            if not members:
                continue
            self.assertTrue(least, seed)
            self.assertEqual({x["name"] for x in got["minimal"]}, {g.names[m] for m in least}, seed)
            for x in got["minimal"]:
                m = g.at[x["name"]]
                self.assertEqual(x["carries"], sum(1 for v in range(n) if m in on[v]), seed)
                self.assertEqual(set(x.get("rests_on_and_is_rested_on_by", ())), {g.names[j] for j in least if j != m and j in on[m] and m in on[j]}, seed)
                blocks += "rests_on_and_is_rested_on_by" in x
        self.assertTrue(blocks)


class Joint(unittest.TestCase):
    def test_equal_users_are_not_an_interception(self):
        # 2 names both 0 and 1, and everything that rests on both rests on 2: barring 2 bars what barring the pair bars.
        # But 3 also names 0 itself, so the pair can be used together on a route that does not pass 2.
        g = graph(5, [(2, 0), (2, 1), (3, 2), (3, 0), (4, 3)])
        got = run(g, "joint", "N.d00", "N.d01")
        self.assertEqual((got["together"], got["one_declaration_with_exactly_these_users"]), (3, "N.d02"))
        self.assertEqual(got["minimal"][0]["of_those_reach_a_factor_without_it"], {"N.d00": 2, "N.d01": 0})

    def test_a_second_way_to_join_them_is_a_second_minimal_member(self):
        g = graph(6, [(2, 0), (2, 1), (3, 2), (4, 0), (4, 1), (5, 3)])
        got = run(g, "joint", "N.d00", "N.d01")
        self.assertEqual((got["together"], got["minimal_members"], got["one_declaration_with_exactly_these_users"]), (4, 2, None))
        self.assertEqual([(x["name"], x["carries"]) for x in got["minimal"]], [("N.d02", 3), ("N.d04", 1)])

    def test_one_name_twice_is_refused(self):
        with self.assertRaises(D.Refused):
            run(graph(2, [(1, 0)]), "joint", "N.d00", "N.d00")
        with self.assertRaises(D.Refused):
            run(graph(2, [(1, 0)]), "joint", "N.d00", "d00")                    # two names of one declaration

    def test_two_names_of_one_declaration_are_one_factor(self):
        g = graph(5, [(2, 0), (2, 1), (3, 0), (4, 1)])
        self.assertEqual(run(g, "joint", "N.d00", "d00", "N.d01")["factors"], ["N.d00", "N.d01"])

    def test_with_three_factors_alone_is_on_that_one_only(self):
        # 3 rests on 0 only, 4 on 0 and 1, 5 on all three
        g = graph(6, [(3, 0), (4, 0), (4, 1), (5, 0), (5, 1), (5, 2)])
        got = run(g, "joint", "N.d00", "N.d01", "N.d02")
        self.assertEqual((got["together"], got["alone"]["N.d00"], got["on_it_and_not_on_all"]["N.d00"]), (1, 2, 3))        # itself and 3; and 4

    def test_a_direction_it_does_not_read_is_refused(self):
        for command in (["joint", "N.d00", "N.d01"], ["gates", "N.d00"], ["counts", "N.d00"], ["respond", "--ban", "N.d00"]):
            with self.assertRaises(SystemExit), contextlib.redirect_stderr(io.StringIO()):
                run(graph(3, [(2, 0), (2, 1)]), *command, "--reverse")


class Edition(unittest.TestCase):
    """What an edition publishes is read back as it was written, and nothing is put in the place of what it does not publish."""

    def setUp(self):
        import graph as G
        self.G, self.td = G, tempfile.TemporaryDirectory()
        self.home = pathlib.Path(self.td.name)
        self.g = graph(6, [(1, 0, 1 | 4), (2, 0, 2 | 32), (2, 1, 8), (4, 2, 4), (5, 4, 16), (5, 0, 1)], modules={3: "M2", 4: "M2", 5: "M2"})
        (self.home / "EDITION.json").write_text(json.dumps({"revision": "f" * 40, "foundation_build": "b", "stages": {"graph": {"secs": 1}}}))

    def tearDown(self):
        self.td.cleanup()

    def publish(self, outside=True, **about):
        g = self.g
        rows = [{"name": n, "kind": "theorem", "module": g.rows[i]["module"], "file": "M.lean", "standing": "developing" if i else "adopted",
                 **({"outside": {"count": i, "statement": []}} if outside else {}), "uses": {g.names[j]: b for j, b in g.out[i].items()}}
                for i, n in enumerate(g.names)]
        self.G.write(self.home / "graph", self.G.compose(rows, "v", {
            "population": {"units_read": 2, "units_left_out": {}}, "layers": {"exact": True, "limits": []},
            "inputs": {"references": D.identity(g)["digest"]}, **about}))
        self.record()

    def record(self, home=None):
        """The edition's own record names what its graph stage wrote, as refresh.py writes it."""
        import refresh
        home = home or self.home
        (home / "EDITION.json").write_text(json.dumps({"revision": "f" * 40, "foundation_build": "b", "stages": {
            "graph": {"secs": 1, "output": refresh.output_digest("graph", [home / "graph"])}}}))

    def bound(self, modules=None, **about):
        """Published beside facts that give every declaration a module."""
        sha = self.facts({3: "M2", 4: "M2", 5: "M2"} if modules is None else modules)
        self.publish(inputs={"references": D.identity(self.g)["digest"], "facts.jsonl": sha}, **about)
        return sha

    def test_the_published_graph_is_the_graph(self):
        sha = self.bound()
        got = D.from_edition(self.home)
        self.assertEqual((got.about["layers"], D.standing(got), D.identity(got)["facts"]), ("exact", (True, []), sha))
        self.publish()
        got = D.from_edition(self.home)
        self.assertEqual((got.names, got.out, got.into), (self.g.names, self.g.out, self.g.into))
        ok, why = D.standing(got)                             # no facts: nothing says where a declaration is (34-V42)
        self.assertEqual((got.about["layers"], ok, len(why)), ("exact", False, 1))
        self.assertIn("6 of 6 declarations have no module", why[0])
        self.assertFalse(run(got, "used-by", "N.d00", "--in", "M2")["complete"])
        self.assertEqual([r["outside"] for r in got.rows], [0, 1, 2, 3, 4, 5])
        self.assertEqual([r["tier"] for r in got.rows][:2], ["foundation", None])            # no facts here: only what the graph says
        self.assertEqual(D.identity(got)["digest"], D.identity(self.g)["digest"])

    def test_a_count_the_edition_does_not_hold_is_not_a_zero(self):
        self.publish(outside=False)
        got = D.from_edition(self.home)
        self.assertEqual({r["outside"] for r in got.rows}, {None})
        self.assertIsNone(D.cmd_coverage(got, None)["references_outside_not_followed"])

    def test_what_the_graph_leaves_out_is_said(self):
        self.bound(population={"units_read": 1, "units_left_out": {"U": "failed"}}, layers={"exact": False, "limits": ["a selection"]})
        got = D.from_edition(self.home)
        self.assertEqual(D.standing(got), (False, ["1 units were not read, and their references are unknown", "a selection"]))

    def test_an_edition_without_a_graph_is_refused_with_the_reason(self):
        (self.home / "EDITION.json").write_text(json.dumps({"stages": {"graph": {"failed": "graph.py build failed (exit 1): no facts"}}}))
        with self.assertRaises(D.Refused) as e:
            D.from_edition(self.home)
        self.assertIn("publishes no graph", str(e.exception))
        self.assertIn("no facts", str(e.exception))

    def facts(self, modules):
        d = self.home / "facts"
        d.mkdir(exist_ok=True)
        (d / "facts.jsonl").write_text("".join(json.dumps({"name": n, "module": modules.get(i, "M"), "tier": "research"}) + "\n"
                                                for i, n in enumerate(self.g.names)))
        return D.tree.file_sha(d / "facts.jsonl")

    def test_facts_other_than_the_ones_the_graph_was_written_beside_are_refused(self):
        sha = self.facts({3: "M2", 4: "M2", 5: "M2"})
        self.publish(inputs={"references": D.identity(self.g)["digest"], "facts.jsonl": sha})
        got = D.from_edition(self.home)
        self.assertEqual([r["module"] for r in got.rows], ["M", "M", "M", "M2", "M2", "M2"])
        self.assertEqual(run(got, "used-by", "N.d00", "--in", "M2")["count"], 1)
        self.facts({})                                          # another edition's facts in its place: every module is M
        with self.assertRaises(D.Refused) as e:
            D.from_edition(self.home)
        self.assertIn("not the file this graph was written beside", str(e.exception))

    def test_a_graph_and_facts_of_another_edition_are_not_this_edition(self):
        """34-V8(2).  Another edition's graph and facts, whole and agreeing with each other, under this edition's record."""
        import shutil
        sha = self.facts({3: "M2", 4: "M2", 5: "M2"})
        self.publish(inputs={"references": D.identity(self.g)["digest"], "facts.jsonl": sha})
        self.assertEqual(run(D.from_edition(self.home), "used-by", "N.d00", "--in", "M2")["count"], 1)
        good = (self.home / "EDITION.json").read_text()
        old = pathlib.Path(self.td.name) / "old"
        old.mkdir()
        self.home, home = old, self.home                      # an earlier edition: 5 did not refer to 0, and nothing was in M2
        self.g = graph(6, [(1, 0, 1 | 4), (2, 0, 2 | 32), (2, 1, 8), (4, 2, 4), (5, 4, 16)])
        sha = self.facts({})
        self.publish(inputs={"references": D.identity(self.g)["digest"], "facts.jsonl": sha})
        self.assertEqual(run(D.from_edition(old), "used-by", "N.d00", "--in", "M2")["count"], 0)
        for part in ("graph", "facts"):
            shutil.rmtree(home / part)
            shutil.copytree(old / part, home / part)
        self.assertEqual((home / "EDITION.json").read_text(), good)
        with self.assertRaises(D.Refused) as e:
            D.from_edition(home)
        self.assertIn("is not the graph that", str(e.exception))
        self.home = home

    def test_facts_the_graph_names_and_that_are_gone_are_refused(self):
        sha = self.facts({3: "M2"})
        self.publish(inputs={"references": D.identity(self.g)["digest"], "facts.jsonl": sha})
        (self.home / "facts" / "facts.jsonl").unlink()
        with self.assertRaises(D.Refused) as e:
            D.from_edition(self.home)
        self.assertIn("is not there, and this graph was written beside it", str(e.exception))

    def test_what_the_writer_found_missing_is_in_every_answer(self):
        """A declaration without facts is not in any module: a selection by module that finds nothing is not a whole answer."""
        d = self.home / "facts"
        d.mkdir()
        (d / "facts.jsonl").write_text("".join(json.dumps({"name": n, "module": "M2", "tier": "research"}) + "\n" for n in self.g.names[:5]))
        self.publish(inputs={"references": D.identity(self.g)["digest"], "facts.jsonl": D.tree.file_sha(d / "facts.jsonl")},
                     complete=False, why_incomplete=["1 declarations have no facts: the graph and the facts are of different builds"])
        got = run(D.from_edition(self.home), "used-by", "N.d00", "--in", "M2", "--transitive")
        self.assertEqual((got["complete"], got["count"], got["count_everywhere"]), (False, 3, 4))
        self.assertIn("have no facts", got["why_not"][0])
        self.publish(inputs={"references": D.identity(self.g)["digest"], "facts.jsonl": D.tree.file_sha(d / "facts.jsonl")})
        got = run(D.from_edition(self.home), "used-by", "N.d00", "--in", "M2", "--transitive")
        self.assertEqual((got["complete"], len(got["why_not"])), (False, 1))        # the reader counts them where the writer did not say

    def test_an_edition_that_does_not_name_its_graph_is_not_whole(self):
        self.bound()
        (self.home / "EDITION.json").write_text(json.dumps({"revision": "f" * 40, "foundation_build": "b", "stages": {"graph": {"secs": 1}}}))
        ok, why = D.standing(D.from_edition(self.home))
        self.assertEqual((ok, len(why)), (False, 1))
        self.assertIn("does not name the graph it wrote", why[0])

    def test_a_module_that_is_not_known_is_not_a_place_nothing_is_in(self):
        """34-V42(2).  Facts that are bound and empty, a row without a module, two rows that disagree: none gives a whole answer."""
        d = self.home / "facts"
        d.mkdir()
        row = lambda n, m: json.dumps({"name": n, **({} if m is ... else {"module": m}), "tier": "research"}) + "\n"
        names = self.g.names
        cases = {"empty": "", "a module left out": "".join(row(n, ... if i == 4 else "M2") for i, n in enumerate(names)),
                 "null": "".join(row(n, None if i == 4 else "M2") for i, n in enumerate(names)),
                 "blank": "".join(row(n, " " if i == 4 else "M2") for i, n in enumerate(names)),
                 "two rows that disagree": "".join(row(n, "M2") for n in names) + row(names[4], "M"),
                 "the same two the other way": row(names[4], "M") + "".join(row(n, "M2") for n in names)}
        seen = {}
        for case, text in cases.items():
            (d / "facts.jsonl").write_text(text)
            self.publish(inputs={"references": D.identity(self.g)["digest"], "facts.jsonl": D.tree.file_sha(d / "facts.jsonl")})
            g = D.from_edition(self.home)
            got = run(g, "used-by", "N.d00", "--in", "M2", "--transitive")
            self.assertFalse(got["complete"], case)
            self.assertIn("have no module in this edition's facts", got["why_not"][0], case)
            self.assertIsNone(g.rows[4]["module"], case)
            seen[case] = (got["count"], [r["module"] for r in g.rows])
        self.assertEqual(seen["two rows that disagree"], seen["the same two the other way"])       # not for the order to say
        (d / "facts.jsonl").write_text("".join(row(n, "M2") for n in names) + row(names[4], "M2"))   # twice and the same: one row
        self.publish(inputs={"references": D.identity(self.g)["digest"], "facts.jsonl": D.tree.file_sha(d / "facts.jsonl")})
        self.assertTrue(run(D.from_edition(self.home), "used-by", "N.d00", "--in", "M2")["complete"])

    def test_one_edition_is_read_though_its_name_is_given_to_another(self):
        """34-V42(1).  `current` is given to another edition after the first file is read: the answer is the first's alone."""
        top = pathlib.Path(self.td.name)
        a, b = top / "a", top / "b"
        for home, edges, modules in ((a, [(1, 0, 1), (5, 0, 1)], {5: "Focus"}), (b, [(1, 0, 1), (2, 0, 1)], {1: "Focus"})):
            home.mkdir()
            self.home, self.g = home, graph(6, edges)
            self.bound(modules)
        (top / "current").symlink_to(a)
        was, calls = D.tree.read_json, []

        def switching(path):
            got = was(path)
            if not calls:
                calls.append(path)
                os.symlink(b, top / "next")
                os.replace(top / "next", top / "current")
            return got
        D.tree.read_json = switching
        try:
            g = D.load(str(top / "current"))
        finally:
            D.tree.read_json = was
        self.assertTrue(calls and (top / "current").resolve() == b.resolve())
        self.assertEqual(D.identity(g)["digest"], D.identity(D.from_edition(a))["digest"])
        self.assertEqual([x["name"] for x in run(g, "used-by", "N.d00", "--in", "Focus")["items"]], ["N.d05"])
        self.assertEqual([x["name"] for x in run(D.from_edition(b), "used-by", "N.d00", "--in", "Focus")["items"]], ["N.d01"])
        self.home = top

    def test_facts_the_graph_does_not_name_are_not_read(self):
        self.facts({3: "M2"})
        self.publish()
        got = D.from_edition(self.home)
        self.assertEqual({r["module"] for r in got.rows}, {None})
        self.assertIn("this graph names no facts", " ".join(got.about["limits"]))

    def test_a_changed_file_is_refused(self):
        self.publish()
        p = self.home / "graph" / "uses.json"
        doc = json.loads(p.read_text())
        doc["uses"][5] = [0, 1]
        p.write_bytes(self.G.packed(doc))
        with self.assertRaises(D.Refused) as e:
            D.from_edition(self.home)
        self.assertIn("is not the file the edition wrote", str(e.exception))

    def test_edges_other_than_the_ones_it_was_written_from_are_refused(self):
        self.publish(inputs={"references": "0" * 32})
        with self.assertRaises(D.Refused) as e:
            D.from_edition(self.home)
        self.assertIn("are not the ones it was written from", str(e.exception))


class Every(unittest.TestCase):
    """Each family against its own definition, written out over every declaration and every pair of small graphs,
    some of them with declarations that refer to each other."""

    def setUp(self):
        self.cases = []
        for seed in range(120):
            r = random.Random(1000 + seed)
            n = r.randint(3, 9)
            loops = seed % 3 == 0
            edges = [(i, j) for i in range(n) for j in range(n) if (i != j or loops) and (i < j or loops and r.random() < 0.15) and r.random() < 0.4]
            adj = [sorted(j for a, j in edges if a == i) for i in range(n)]
            self.cases.append((n, edges, adj, r))

    @staticmethod
    def below(adj, v):
        """What v rests on by one step or more."""
        seen, todo = set(), [v]
        while todo:
            for j in adj[todo.pop()]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        return seen

    def test_single_use(self):
        for n, edges, adj, _ in self.cases:
            g = graph(n, edges)
            users = [{a for a, j in edges if j == i and a != i} for i in range(n)]
            got = run(g, "every", "single-use", "--limit", "1000")
            self.assertEqual({r["name"]: r["user"] for r in got["items"]}, {g.names[i]: g.names[min(u)] for i, u in enumerate(users) if len(u) == 1}, edges)
            self.assertEqual((got["considered"], sum(got["by_users"].values()), got["by_users"].get("0", 0), got["by_users"].get("1", 0)),
                             (n, n, sum(1 for u in users if not u), sum(1 for u in users if len(u) == 1)), edges)
        g = graph(4, [(1, 0), (2, 3)], modules={0: "A", 1: "A", 2: "A", 3: "B"})
        got = run(g, "every", "single-use")
        self.assertEqual(([r["user_in_the_same_module"] for r in got["items"]], got["in_the_same_module_as_the_user"]), ([True, False], 1))
        self.assertEqual([r["name"] for r in run(g, "every", "single-use", "--in", "B")["items"]], ["N.d03"])
        with self.assertRaises(D.Refused):
            run(g, "every", "single-use", "--in", "Nowhere")

    def test_alike(self):
        seen = 0
        for n, edges, adj, _ in self.cases:
            g = graph(n, edges)
            on = [frozenset(self.below(adj, i)) for i in range(n)]
            want = collections.defaultdict(set)
            for i in range(n):
                if on[i]:
                    want[on[i]].add(g.names[i])
            got = run(g, "every", "alike", "--limit", "1000")
            self.assertEqual(sorted(map(tuple, (r["members"] for r in got["items"]))), sorted(tuple(sorted(m)) for m in want.values() if len(m) > 1), edges)
            for r in got["items"]:
                ms = [g.at[m] for m in r["members"]]
                self.assertEqual((r["rests_on"], r.get("refer_to_each_other", False)), (len(on[ms[0]]), all(m in on[m] for m in ms)), edges)
                seen += 1
            self.assertEqual((got["rest_on_nothing_here"], got["alone_in_what_they_rest_on"], got["declarations_listed"]),
                             (sum(1 for o in on if not o), sum(1 for m in want.values() if len(m) == 1), sum(len(m) for m in want.values() if len(m) > 1)), edges)
        self.assertGreater(seen, 50)

    def test_alike_by_what_they_rest_on_and_by_how_many_routes(self):
        """The paired reading (inventory #46, revision 3): the same sets, by membership and by the exact rows."""
        # 1 on 0.  2 refers to 0 and 1: two routes to 0.  3 and 4 refer to 1 alone: one route to 0.  All three rest on {0, 1}.
        g = graph(7, [(1, 0), (2, 0), (2, 1), (3, 1), (4, 1), (5, 6), (6, 5)], modules={2: None, 3: None, 4: "M2"})
        got = run(g, "every", "alike")
        self.assertEqual([(r["members"], r["by_routes"], r["modules"], r.get("module_not_known")) for r in got["items"]],
                         [(["N.d02", "N.d03", "N.d04"], [2, 1], 1, 2), (["N.d05", "N.d06"], None, 1, None)])     # 34-V48: unknown is no module
        self.assertEqual((got["sets_alike_in_every_count_of_routes"], got["sets_the_counts_of_routes_divide"], got["sets_whose_counts_are_not_defined"],
                          got["declarations_listed"], got["declarations_still_alike_by_routes"]), (0, 1, 1, 5, 2))
        for n, edges, adj, _ in self.cases[:60]:              # against every route walked: a set is divided exactly as the walks say
            if any(i >= j for i, j in edges):
                continue
            for r in run(graph(n, edges), "every", "alike", "--limit", "1000")["items"]:
                walks = collections.Counter(frozenset(Score.routes(adj, int(m[3:])).items()) for m in r["members"])
                self.assertEqual(r["by_routes"], sorted(walks.values(), reverse=True))

    def test_together_is_what_joint_says_of_each_pair(self):
        listed = carried = 0
        for n, edges, adj, _ in self.cases:
            g = graph(n, edges)
            on = [self.below(adj, i) for i in range(n)]
            direct = [{a for a, j in edges if j == i and a != i} for i in range(n)]
            for least in (1, 2):
                got = run(g, "every", "together", "--at-least", str(least), "--limit", "1000")
                rows = {(r["x"], r["y"]): r for r in got["items"]}
                pairs = nested = stood = 0
                for x, y in itertools.combinations(range(n), 2):
                    c = len(direct[x] & direct[y])
                    if c < least:
                        self.assertNotIn((g.names[x], g.names[y]), rows, edges)
                        continue
                    pairs += 1
                    joint = run(g, "joint", g.names[x], g.names[y])
                    if x in on[y] or y in on[x]:
                        nested += 1
                    elif joint["one_declaration_with_exactly_these_users"] is not None:
                        stood += 1
                    else:
                        r = rows.pop((g.names[x], g.names[y]))
                        self.assertEqual((r["referred_to_together_by"], r["rest_on_both"], r.get("never_apart", False)),
                                         (c, joint["together"], direct[x] == direct[y]), edges)
                        listed += 1
                self.assertEqual(rows, {}, edges)
                self.assertEqual((got["pairs_referred_to_together"], got["one_rests_on_the_other"], got["one_declaration_stands_for_the_pair"]),
                                 (pairs, nested, stood), edges)
                carried += stood
        self.assertGreater(listed, 30)
        self.assertGreater(carried, 20)

    def test_together_by_hand(self):
        # 2 and 3 each refer to 0 and 1, and nothing stands for the two of them; then 4 does, and 2 and 3 go through it
        got = run(graph(4, [(2, 0), (2, 1), (3, 0), (3, 1)]), "every", "together")
        self.assertEqual([(r["x"], r["y"], r["referred_to_together_by"], r["rest_on_both"], r.get("never_apart")) for r in got["items"]],
                         [("N.d00", "N.d01", 2, 2, True)])
        got = run(graph(5, [(4, 0), (4, 1), (2, 4), (3, 4), (2, 0), (2, 1), (3, 0), (3, 1)]), "every", "together")
        self.assertEqual((got["items"], got["pairs_referred_to_together"], got["one_rests_on_the_other"], got["one_declaration_stands_for_the_pair"]),
                         ([], 3, 2, 1))                      # 0 with 4 and 1 with 4 are pairs too, and 4 rests on both
        with self.assertRaises(D.Refused):
            run(graph(2, [(0, 1)]), "every", "together", "--at-least", "0")
        with self.assertRaises(D.Refused):                   # nothing at all, and no selection to name (34-V42)
            run(graph(0, []), "every", "together")

    def test_together_counts_every_pair_once_whatever_order_it_was_read_in(self):
        """34-V42, 34-V43.  From one common user up, each count exactly, before and after what is left out; all the pairs
        add up; and the list is the same when the declarations are read in another order."""
        for n, edges, adj, _ in self.cases[:40]:
            g = graph(n, edges)
            users = [[i for i in range(n) if x in adj[i]] for x in range(n)]
            got = run(g, "every", "together", "--at-least", "1", "--rows-from", "2", "--limit", "100000")
            two = run(g, "every", "together", "--limit", "100000")
            hist = {int(c): v for c, v in got["by_how_many_refer_to_both"].items() if c != "columns"}
            direct = [set(u for u in users[i] if u != i) for i in range(n)]
            by = collections.Counter(len(direct[x] & direct[y]) for x in range(n) for y in range(x + 1, n))
            self.assertEqual({c: v[0] for c, v in hist.items()}, {c: k for c, k in by.items() if c})
            self.assertTrue(all(v[0] == v[1] + v[2] + v[3] for v in hist.values()))
            self.assertEqual((got["pairs_of_those_considered"], got["referred_to_together_by_fewer"]), (n * (n - 1) // 2, by[0]))
            self.assertEqual(got["left"], sum(v[3] for v in hist.values()))
            self.assertEqual((got["items"], got["rows_from"], got["direct_only"]), (two["items"], 2, False))
            self.assertEqual(two["pairs_referred_to_together"], sum(v[0] for c, v in hist.items() if c >= 2))
            order = list(range(n))
            random.Random(n).shuffle(order)                  # the same graph by name, its declarations numbered otherwise
            names = [f"N.d{order[i]:02d}" for i in range(n)]
            rows = [{"kind": "theorem", "module": "M", "file": "M.lean", "tier": "research", "outside": 0} for _ in range(n)]
            out = [{} for _ in range(n)]
            at = {order[i]: i for i in range(n)}
            for e in edges:
                out[at[e[0]]][at[e[1]]] = e[2] if len(e) > 2 else 4
            other = D.Graph(names, rows, out, {"from": "test", "layers": "exact", "units_left_out": {}, "units": 1})
            with tempfile.TemporaryDirectory() as d:
                shas = [run(x, "every", "together", "--out", str(pathlib.Path(d) / "rows"))["sha256"] for x in (g, other)]
            self.assertEqual((shas[0], D.identity(g)["digest"]), (shas[1], D.identity(other)["digest"]))

    def test_a_user_in_a_module_not_known_is_not_in_the_same_module(self):
        g = graph(3, [(1, 0), (2, 1)], modules={0: None, 1: None})
        got = run(g, "every", "single-use")
        self.assertEqual([(r["name"], r["user_in_the_same_module"]) for r in got["items"]], [("N.d00", None), ("N.d01", None)])
        self.assertEqual((got["in_the_same_module_as_the_user"], got["module_not_known"]), (0, 2))

    def test_address(self):
        """A namespace is away when none of its declarations is in a module of its own place; only the highest is listed."""
        decls = [("Cascade.Form.Glue.a", "Root.Form.Glue.Windows"),               # at home
                 ("Cascade.Agreement.Rejoining.c", "Root.Agreement.Rejoining.Base"),     # at home
                 ("Cascade.Agreement.Rejoining.Examples.Away.d", "Root.Form.Glue.Windows"),      # away: Agreement has a place
                 ("Cascade.Agreement.Rejoining.Examples.Away.Deep.e", "Root.Form.Glue.Windows"),  # under it: not listed again
                 ("_private.Root.Form.Glue.Windows.0.Cascade.Agreement.Rejoining.Examples.Away.f", "Root.Form.Glue.Windows"),
                 ("Cascade.Agreement.Rejoining.g", "Root.Form.Other"),             # added from elsewhere to a namespace that is at home
                 ("Cascade.World.h", "Root.Form.Other"),                           # named for a type: no directory is World
                 ("Cascade.i", "Root.Form.Other"),                                 # above the depth
                 ("Cascade.Answer.Presupposition.j", "Root.Language.Presupposition.Q"),          # the whole of it is away
                 ("Cascade.Answer.k", "Root.Answer.View"),
                 ("Cascade.Answer.Verdict", "Root.Answer.View"),                   # a type, and what is proved of it elsewhere
                 ("Cascade.Answer.Verdict.eq", "Root.Form.Other"),
                 ("Cascade.Answer.Verdict.Of.more", "Root.Form.Other"),
                 ("Form.Joint.m", "Form.Joint"),                                   # a package that is itself a namespace is part of the place
                 ("Form.Joint.Inner.n", "Form.Typed"),
                 ("Lone.l", None)]
        rows = [{"kind": "theorem", "module": m, "file": "M.lean", "tier": "research", "outside": 0} for _, m in decls]
        g = D.Graph([n for n, _ in decls], rows, [{} for _ in decls], {"from": "test", "layers": "exact", "units_left_out": {}, "units": 1})
        got = run(g, "every", "address")
        away = ["Cascade.Agreement.Rejoining.Examples.Away.Deep.e", "Cascade.Agreement.Rejoining.Examples.Away.d",
                "_private.Root.Form.Glue.Windows.0.Cascade.Agreement.Rejoining.Examples.Away.f"]
        self.assertEqual(got["items"], [
            {"namespace": "Cascade.Agreement.Rejoining.Examples", "declarations": 3, "of_those_considered": 3, "in_modules": ["Root.Form.Glue.Windows"],
             "modules": 1, "members": away},
            {"namespace": "Cascade.Answer.Presupposition", "declarations": 1, "of_those_considered": 1, "in_modules": ["Root.Language.Presupposition.Q"],
             "modules": 1, "members": ["Cascade.Answer.Presupposition.j"]}])
        self.assertEqual((got["considered"], got["root"], got["named_above_that_depth"], got["without_a_module"], got["under_a_name_no_directory_has"],
                          got["under_a_declaration's_name"], got["declarations_listed"], got["of_those_considered_listed"]),
                         (16, "Cascade", 1, 1, 1, 2, 4, 4))
        deep = run(g, "every", "address", "--depth", "2")
        self.assertEqual([(r["namespace"], r["declarations"]) for r in deep["items"]],
                         [("Cascade.Agreement.Rejoining.Examples", 3), ("Form.Joint.Inner", 1)])   # no directory is Answer.Presupposition
        self.assertEqual(deep["under_a_name_no_directory_has"], 3)                 # Answer.Presupposition and the two under Answer.Verdict
        self.assertEqual(run(g, "every", "address", "--in", "Root.Language")["count"], 1)
        one = run(g, "every", "address", "--in", "Cascade.Agreement.Rejoining.Examples.Away.d")    # one of three is looked at (34-V44)
        self.assertEqual((one["considered"], one["declarations_listed"], one["of_those_considered_listed"], one["items"][0]["of_those_considered"]),
                         (1, 3, 1, 1))
        with self.assertRaises(D.Refused):
            run(g, "every", "address", "--depth", "0")
        with self.assertRaises(D.Refused):
            run(g, "every", "address", "--root", "Nothing")

    def placed(self, decls):
        rows = [{"kind": "theorem", "module": m, "file": "M.lean", "tier": "research", "outside": 0} for _, m in decls]
        return D.Graph([n for n, _ in decls], rows, [{} for _ in decls], {"from": "test", "layers": "exact", "units_left_out": {}, "units": 1})

    def test_what_is_named_under_a_declaration_is_in_no_namespace(self):
        """34-V45.  A type away from home is listed alone, wherever its own lemma is proved: the lemma neither joins it nor brings it home."""
        for law in ("Lib.B.Laws", "Lib.A.Home"):
            got = run(self.placed([("Cascade.A.T", "Lib.B.Types"), ("Cascade.A.T.eq", law), ("Cascade.C.x", "Lib.A.Home")]), "every", "address")
            self.assertEqual([(r["namespace"], r["members"]) for r in got["items"]], [("Cascade.A", ["Cascade.A.T"])], law)
            self.assertEqual((got["considered"], got["under_a_declaration's_name"], got["under_a_name_no_directory_has"], got["declarations_listed"]),
                             (3, 1, 1, 1), law)

    def test_the_root_is_said_and_is_not_for_the_order_to_choose(self):
        """34-V44.  Two first parts as common as each other: the same answer whichever is read first, and --root asks for the other."""
        decls = [("Cascade.A.x", "Lib.B.Misc"), ("Other.B.y", "Lib.A.Home")]
        got, back = (run(self.placed(d), "every", "address") for d in (decls, decls[::-1]))
        self.assertEqual((got["root"], got["items"]), (back["root"], back["items"]))
        self.assertEqual((got["root"], [r["namespace"] for r in got["items"]]), ("Other", ["Other.B"]))
        asked = run(self.placed(decls), "every", "address", "--root", "Cascade")
        self.assertEqual((asked["root"], [r["namespace"] for r in asked["items"]]), ("Cascade", ["Cascade.A"]))
        private = [("_private.Lib.B.Misc.0.Cascade.A.p", "Lib.B.Misc"), ("_private.Lib.B.Misc.0.Cascade.A.q", "Lib.B.Misc"), ("Cascade.C.x", "Lib.A.Home")]
        got = run(self.placed(private), "every", "address")                         # a private name is read as it was written
        self.assertEqual((got["root"], [(r["namespace"], r["declarations"]) for r in got["items"]]), ("Cascade", [("Cascade.A", 2)]))

    def test_the_whole_list_has_one_digest_and_says_what_it_is_of(self):
        n, edges, adj, _ = self.cases[0]
        g = graph(n, edges)
        with tempfile.TemporaryDirectory() as d:
            out = pathlib.Path(d) / "rows.jsonl"
            got = run(g, "every", "single-use", "--out", str(out))
            again = run(graph(n, list(reversed(edges))), "every", "single-use", "--out", str(out))
            self.assertEqual((got["sha256"], got["count"], got["of"]["digest"]), (again["sha256"], len(out.read_text().splitlines()), again["of"]["digest"]))
        self.assertTrue(got["complete"])
        g.about["units_left_out"] = {"M9": "not built"}
        self.assertEqual((run(g, "every", "alike")["complete"], len(run(g, "every", "alike")["why_not"])), (False, 1))


class Score(unittest.TestCase):
    """The prime reading (inventory #46): the score by the parent rule, by the forward count of the row, and by walking
    every route; what a cycle leaves undefined; primes that are the names' own; and repair against a clean computation."""

    @staticmethod
    def routes(par, v):
        """Every route of one step or more from v, walked one at a time: {where it ends: how many}."""
        out, todo = collections.Counter(), [v]
        while todo:
            for j in par[todo.pop()]:
                out[j] += 1
                todo.append(j)
        return out

    def dags(self):
        for seed in range(60):
            r = random.Random(4600 + seed)
            n = r.randint(2, 11)
            yield n, [(i, j) for i in range(n) for j in range(i) if r.random() < 0.35], r

    def test_by_hand(self):
        got = run(graph(4, [(1, 0), (2, 0), (3, 1), (3, 2)]), "score")
        self.assertEqual([(r["name"], r["score"], r["depth"], r["parents"]) for r in got["items"]],
                         [("N.d00", 0, 0, 0), ("N.d01", 1, 1, 1), ("N.d02", 1, 1, 1), ("N.d03", 4, 2, 2)])
        self.assertEqual((got["both_computations_agree"], got["of_population"], got["defined"], got["roots"], got["sum_of_scores"],
                          got["sum_of_squared_scores"], got["largest_score"], got["deepest"], got["row_entries"], got["largest_exponent"]),
                         (4, 4, 4, 1, 6, 18, 4, 2, 5, 2))
        self.assertEqual((got["by_depth"], got["of"]["digest"]), ({"0": 1, "1": 2, "2": 1}, D.identity(graph(4, [(1, 0), (2, 0), (3, 1), (3, 2)]))["digest"]))
        row = run(graph(4, [(1, 0), (2, 0), (3, 1), (3, 2)]), "score", "N.d03")
        self.assertEqual([(r["name"], r["exponent"]) for r in row["items"]], [("N.d03", 1), ("N.d00", 2), ("N.d01", 1), ("N.d02", 1)])
        self.assertEqual((row["score"], row["sum_of_the_row_less_one"], row["depth"]), (4, 4, 2))
        self.assertEqual(row["items"][0]["prime"], D.prime_of("N.d03"))

    def test_three_computations_agree_on_every_declaration(self):
        for n, edges, _ in self.dags():
            g = graph(n, edges)
            par = [sorted(j for i, j in edges if i == v) for v in range(n)]
            got = run(g, "score", "--limit", "1000")
            walked = [sum(self.routes(par, v).values()) for v in range(n)]
            self.assertEqual([r["score"] for r in got["items"]], walked)
            self.assertEqual((got["both_computations_agree"], got["row_entries"], got["sum_of_squared_exponents"]),
                             (n, sum(len(self.routes(par, v)) for v in range(n)), sum(k * k for v in range(n) for k in self.routes(par, v).values())))
            for v in range(n):                                 # the product itself, where it is small enough to write out
                F = lambda x: D.prime_of(g.names[x]) * math.prod(F(y) for y in par[x])
                row = run(g, "score", g.names[v], "--limit", "1000")["items"]
                self.assertEqual(math.prod(r["prime"] ** r["exponent"] for r in row), F(v))

    def test_declarations_that_refer_to_each_other_have_no_finite_score(self):
        g = graph(6, [(1, 2), (2, 1), (3, 1), (1, 0), (4, 0), (5, 5), (5, 0)])     # 1 and 2 each other; 3 on them; 5 refers to itself
        got = run(g, "score")
        self.assertEqual([r["score"] for r in got["items"]], [0, None, None, None, 1, 1])
        self.assertEqual((got["defined"], got["not_defined"], got["sets_that_refer_to_each_other"], got["declarations_in_them"], got["sets"],
                          got["references_to_itself"], got["both_computations_agree"]), (3, 3, 1, 2, [["N.d01", "N.d02"]], 1, 6))
        self.assertEqual([r["score_with_sets_as_one"] for r in got["items"]], [0, 1, 1, 2, 1, 1])
        self.assertEqual((got["as_one"]["units"], got["as_one"]["references_inside_a_set"], got["as_one"]["references_that_became_one"]), (5, 2, 0))
        row = run(g, "score", "N.d03")
        self.assertEqual((row["score"], row["sum_of_the_row_less_one"], row["score_with_sets_as_one"]), ("not defined", "not defined", 2))
        self.assertGreater(row["not_defined_coordinates"], 0)

    def test_a_disagreement_answers_nothing(self):
        was = D.route_counts
        D.route_counts = lambda adj, v, first=None: ({j: 1 for j in adj[v]}, set())        # a count that forgets what is further down
        try:
            with self.assertRaises(D.Refused) as e:
                run(graph(3, [(1, 0), (2, 1)]), "score")
        finally:
            D.route_counts = was
        self.assertIn("the two computations of the score differ", str(e.exception))
        D.route_counts = lambda adj, v, first=None: ({j: 1 for j in adj[v]}, set())
        try:
            with self.assertRaises(D.Refused) as e:              # one declaration's row is compared too
                run(graph(3, [(1, 0), (2, 1)]), "score", "N.d02")
        finally:
            D.route_counts = was
        self.assertIn("differ for N.d02", str(e.exception))
        row = run(graph(3, [(1, 0), (2, 1)]), "score", "N.d02")
        self.assertEqual((row["score"], row["sum_of_the_row_less_one"], row["both_computations_agree"], row["compared_for"]),
                         (2, 2, True, "this declaration alone"))

    def test_on_a_cycle_no_coordinate_is_finite_and_nothing_is_largest(self):
        g = graph(2, [(0, 1), (1, 0)])
        row = run(g, "score", "N.d00")
        self.assertEqual((row["items"], row["count"], row["score"], row["not_defined_coordinates"], row["own_coordinate"]),
                         ([], 0, "not defined", 2, "not defined"))
        got = run(g, "score")
        self.assertEqual((got["defined"], got["not_defined"], got["largest_score"], got["deepest"], got["sum_of_scores"]), (0, 2, None, None, 0))
        below = run(graph(3, [(0, 1), (1, 0), (2, 0)]), "score", "N.d02")     # rests on the two: its own coordinate is 1, theirs are not defined
        self.assertEqual(([(r["name"], r["exponent"]) for r in below["items"]], below["own_coordinate"], below["not_defined_coordinates"], below["score"]),
                         ([("N.d02", 1)], 1, 2, "not defined"))

    def test_sets_as_one_are_summed_per_declaration_and_per_unit(self):
        got = run(graph(3, [(0, 1), (1, 0), (1, 2)]), "score")["as_one"]      # A and B each other, B on C: two units of scores 1 and 0
        self.assertEqual((got["units"], got["units_considered"], got["sum_of_scores_over_declarations"], got["sum_of_scores_over_units"], got["largest_score"]),
                         (2, 2, 2, 1, 1))
        self.assertNotIn("sum_of_scores", got)

    def test_a_prime_is_the_names_own(self):
        known = {2, 3, 61, 2 ** 61 - 1, 1000000007}
        false = {1, 561, 3215031751, 341550071728321, (2 ** 31 - 1) * (2 ** 31 + 11), 3825123056546413051}   # the last passes nine witnesses
        self.assertTrue(all(D.is_prime(p) for p in known) and not any(D.is_prime(c) for c in false))
        with self.assertRaises(ValueError):                    # the least composite all twelve pass: not answered
            D.is_prime(318665857834031151167461)
        names = [f"Cascade.Some.name{i}" for i in range(300)]
        primes = [D.prime_of(x) for x in names]
        self.assertEqual(len(set(primes)), 300)
        self.assertTrue(all(2 ** 60 < p < 2 ** 61 + 10 ** 6 and D.is_prime(p) and pow(2, p - 1, p) == 1 for p in primes))
        for n, edges, r in list(self.dags())[:12]:           # the same declarations numbered otherwise: the same primes, the same rows
            g, order = graph(n, edges), list(range(n))
            r.shuffle(order)
            at = {order[i]: i for i in range(n)}
            out = [{} for _ in range(n)]
            for i, j in edges:
                out[at[i]][at[j]] = 4
            rows = [{"kind": "theorem", "module": "M", "file": "M.lean", "tier": "research", "outside": 0} for _ in range(n)]
            other = D.Graph([f"N.d{order[i]:02d}" for i in range(n)], rows, out, {"from": "test", "layers": "exact", "units_left_out": {}, "units": 1})
            got, same = run(g, "score", "--limit", "1000"), run(other, "score", "--limit", "1000")
            self.assertEqual((got["rows_sha256"], got["primes"], got["items"]), (same["rows_sha256"], same["primes"], same["items"]))
        more = graph(5, [(1, 0)])                              # another declaration beside them changes no prime
        self.assertEqual(run(more, "score")["items"][1]["prime"], run(graph(2, [(1, 0)]), "score")["items"][1]["prime"])

    def test_what_a_change_puts_in_doubt_and_repair_against_a_clean_computation(self):
        """Exactly the declarations whose parents changed and what rests on them are computed again; the rest stand."""
        for n, edges, r in self.dags():
            if len(edges) < 2:
                continue
            with tempfile.TemporaryDirectory() as d:
                then = pathlib.Path(d) / "then.jsonl"
                run(graph(n, edges), "score", "--out", str(then))
                gone = r.choice(edges)
                now = [e for e in edges if e != gone]
                got = run(graph(n + 1, now + [(n, 0)]), "score", "--against", str(then))["against"]      # one reference gone, one declaration new
                par = [sorted(j for i, j in now if i == v) for v in range(n)]
                users = [sorted(i for i, j in now if j == v) for v in range(n)]
                doubt = {gone[0]} | set(D.reach(users, [gone[0]]))
                before = [sum(self.routes([sorted(j for i, j in edges if i == v) for v in range(n)], v).values()) for v in range(n)]
                after = [sum(self.routes(par, v).values()) for v in range(n)]
                self.assertEqual((got["added"], got["gone"], got["direct_parents_changed"], got["in_doubt"]), (1, 0, 1, len(doubt) + 1))
                self.assertEqual((got["changed_outside_the_doubt"], got["repair_gives_what_a_clean_computation_gives"]), (0, True))
                self.assertGreaterEqual(got["score_or_depth_changed"], sum(1 for v in range(n) if before[v] != after[v]))     # or its depth alone
                self.assertTrue(all(before[v] != after[v] for v in doubt))        # a route was lost by every one of them
        with self.assertRaises(D.Refused):
            run(graph(2, [(1, 0)]), "score", "--against", "/nonexistent/list")

    def test_only_a_whole_list_of_the_same_reading_is_compared(self):
        g = graph(4, [(1, 0), (2, 0), (3, 1), (3, 2)], modules={3: "M2"})
        with tempfile.TemporaryDirectory() as d:
            at = lambda name: str(pathlib.Path(d) / name)
            wrote = run(g, "score", "--out", at("whole"))
            lines = pathlib.Path(at("whole")).read_text().splitlines()
            head = json.loads(lines[0])
            self.assertEqual((head["list"], head["count"], head["population"], head["inside"], head["layers"], head["direct_only"], head["complete"],
                              head["of"]["digest"], head["rows_sha256"], head["sha256"], len(lines)),
                             ("score-list-2", 4, 4, None, wrote["layers"], False, True, D.identity(g)["digest"], wrote["list_rows_sha256"],
                              wrote["sha256"], 5))
            self.assertEqual(head["sha256"], D.binding(head, "".join(x + "\n" for x in lines[1:])))
            self.assertNotEqual(wrote["rows_sha256"], wrote["list_rows_sha256"])     # the exact rows have their own digest
            same = run(g, "score", "--against", at("whole"))["against"]
            self.assertEqual((same["added"], same["gone"], same["in_doubt"], same["repair_gives_what_a_clean_computation_gives"],
                              same["then"]["rows_sha256"], same["then"]["sha256"]), (0, 0, 0, True, wrote["list_rows_sha256"], wrote["sha256"]))
            self.assertIn("rows are not compared", same["compared"])
            run(g, "score", "--in", "M2", "--out", at("part"))                 # a selection
            run(g, "score", "N.d03", "--out", at("row"))                       # one declaration's row
            run(g, "score", "--layers", "statement", "--out", at("other"))     # another reading of the references
            pathlib.Path(at("short")).write_text("\n".join(lines[:-1]) + "\n")                                 # a row lost
            pathlib.Path(at("edited")).write_text("\n".join(lines).replace('"score": 4', '"score": 5') + "\n")   # a row changed
            pathlib.Path(at("bare")).write_text("\n".join(lines[1:]) + "\n")                                   # no first line
            odd = dict(json.loads(lines[1]), parents="one")
            text = json.dumps(odd, sort_keys=True) + "\n"
            said = {**head, "count": 1, "population": 1, "rows_sha256": hashlib.sha256(text.encode()).hexdigest()}
            pathlib.Path(at("odd")).write_text(json.dumps({**said, "sha256": D.binding(said, text)}) + "\n" + text)
            pathlib.Path(at("empty")).write_text("")
            for name, why in (("part", "a selection"), ("row", "first line"), ("other", "layers"), ("short", "counts and digests"),
                              ("edited", "counts and digests"), ("bare", "first line"), ("odd", "not a row of scores"), ("empty", "first line")):
                with self.assertRaises(D.Refused, msg=name) as e:
                    run(g, "score", "--against", at(name))
                self.assertIn(why, str(e.exception), name)
            for args in (("N.d03", "--against", at("whole")), ("N.d03", "--in", "M2"), ("--in", "M2", "--against", at("whole"))):
                with self.assertRaises(D.Refused, msg=args):
                    run(g, "score", *args)

    def test_a_comparison_needs_both_readings_whole_and_the_line_the_rows_were_written_under(self):
        edges = [(1, 0), (2, 0), (3, 1), (3, 2)]
        g = graph(4, edges)
        with tempfile.TemporaryDirectory() as d:
            at = lambda name: str(pathlib.Path(d) / name)
            run(g, "score", "--out", at("whole"))
            lines = pathlib.Path(at("whole")).read_text().splitlines()
            head, text = json.loads(lines[0]), "".join(x + "\n" for x in lines[1:])

            def put(name, first, rows=text, rebind=True):      # a list as someone might make it, its digests made to fit
                first = dict(first)
                if rebind and "rows_sha256" in first:
                    first["rows_sha256"] = hashlib.sha256(rows.encode()).hexdigest()
                if rebind and "sha256" in first:
                    first["sha256"] = D.binding(first, rows)
                pathlib.Path(at(name)).write_text(json.dumps(first, sort_keys=True) + "\n" + rows)
            # something was left out when the earlier list was written: what is new now may only be what was not read then
            short = graph(2, [(1, 0)])
            short.about["units_left_out"] = {"M9": "not built"}
            self.assertFalse(run(short, "score", "--out", at("partial"))["complete"])
            with self.assertRaises(D.Refused) as e:
                run(graph(3, [(1, 0)]), "score", "--against", at("partial"))
            self.assertIn("not all read exactly", str(e.exception))
            # or is left out now
            lacking = graph(4, edges)
            lacking.about["units_left_out"] = {"M9": "not built"}
            with self.assertRaises(D.Refused) as e:
                run(lacking, "score", "--against", at("whole"))
            self.assertIn("could be what was not read", str(e.exception))
            # layers that are not exact are not compared, then or now
            loose = graph(4, edges)
            loose.about.update(layers="approximate", limits=["the layers are not exact"])
            run(loose, "score", "--out", at("loose"))
            for now, then in ((g, "loose"), (loose, "whole")):
                with self.assertRaises(D.Refused, msg=then):
                    run(now, "score", "--against", at(then))
            # a first line must say all it is to say, each as the kind of thing it is, even with digests that fit
            for key in D.SCORE_HEAD:
                put("lacks", {k: v for k, v in head.items() if k != key})
                with self.assertRaises(D.Refused, msg=key) as e:
                    run(g, "score", "--against", at("lacks"))
                self.assertIn("first line", str(e.exception), key)
            for key, odd in (("complete", 1), ("direct_only", 0), ("population", True), ("of", "x"), ("of", {}), ("inside", False), ("layers", "statement")):
                put("odd", {**head, key: odd})
                with self.assertRaises(D.Refused, msg=key):
                    run(g, "score", "--against", at("odd"))
            # the rows of one reading under the line of another: the row digest still fits, the binding does not
            run(g, "score", "--layers", "statement", "--out", at("statement"))
            other = pathlib.Path(at("statement")).read_text().splitlines()
            said = json.loads(other[0])
            put("relabelled", {**said, "layers": head["layers"]}, "".join(x + "\n" for x in other[1:]), rebind=False)
            with self.assertRaises(D.Refused) as e:
                run(g, "score", "--against", at("relabelled"))
            self.assertIn("written under", str(e.exception))
            put("unsaid", {**head, "complete": False}, rebind=False)
            with self.assertRaises(D.Refused) as e:
                run(g, "score", "--against", at("unsaid"))
            self.assertIn("written under", str(e.exception))
            # a selection now is refused though it selects everything
            everything = run(g, "score", "--in", "N")
            self.assertEqual(everything["considered"], 4)
            with self.assertRaises(D.Refused) as e:
                run(g, "score", "--in", "N", "--against", at("whole"))
            self.assertIn("leave --in out", str(e.exception))
            # a row that lacks a field is no row, whatever the digests say: absent is not null
            cyc = graph(3, [(1, 0), (0, 1), (2, 1)])
            run(cyc, "score", "--out", at("cyc"))
            cl = pathlib.Path(at("cyc")).read_text().splitlines()
            ch = json.loads(cl[0])
            for key in ("score", "depth", "parents", "parents_digest", "name"):
                rows = [json.loads(x) for x in cl[1:]]
                self.assertIsNone(rows[0]["score"])
                del rows[0][key]
                put("fieldless", ch, "".join(json.dumps(r, sort_keys=True) + "\n" for r in rows))
                with self.assertRaises(D.Refused, msg=key) as e:
                    run(cyc, "score", "--against", at("fieldless"))
                self.assertIn("not a row of scores", str(e.exception), key)
            self.assertEqual(run(cyc, "score", "--against", at("cyc"))["against"]["in_doubt"], 0)

    def test_a_selection_lists_its_own_and_counts_over_all(self):
        g = graph(4, [(1, 0), (2, 0), (3, 1), (3, 2)], modules={3: "M2"})
        got = run(g, "score", "--in", "M2")
        self.assertEqual((got["considered"], [r["name"] for r in got["items"]], got["sum_of_scores"], got["both_computations_agree"], got["of_population"]),
                         (1, ["N.d03"], 4, 4, 4))
        g.about["units_left_out"] = {"M9": "not built"}
        self.assertFalse(run(g, "score")["complete"])
        with self.assertRaises(D.Refused):
            run(graph(0, []), "score")


if __name__ == "__main__":
    unittest.main()
