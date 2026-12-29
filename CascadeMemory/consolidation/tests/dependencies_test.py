#!/usr/bin/env python3
"""dependencies.py against plain enumeration on small random graphs, and on graphs where the diagram of labels misleads.

    python3 CascadeMemory/consolidation/tests/dependencies_test.py           (no Lean)
"""
import contextlib
import io
import itertools
import json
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

    def test_joint(self):
        for seed, (adj, _, routes, rng) in enumerate(self.cases):
            g = graph(len(adj), [(i, j) for i, es in enumerate(adj) for j in es])
            rests = {i: {p[0] for p in routes if p[-1] == i} for i in range(len(adj))}           # with itself
            factors = rng.sample(range(len(adj)), rng.choice((2, 2, 3)))
            members = set.intersection(*(rests[f] for f in factors))
            least = {m for m in members if not any(p[0] == m and p[-1] in members and len(p) > 1 for p in routes)}
            got = run(g, "joint", *(g.names[f] for f in factors), "--limit", "1000", "--minimal", "1000")
            self.assertEqual(got["together"], len(members), seed)
            self.assertEqual(got["alone"], {g.names[f]: len(rests[f] - members) for f in factors}, seed)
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

    def test_the_published_graph_is_the_graph(self):
        self.publish()
        got = D.from_edition(self.home)
        self.assertEqual((got.names, got.out, got.into), (self.g.names, self.g.out, self.g.into))
        self.assertEqual((got.about["layers"], D.standing(got)), ("exact", (True, [])))
        self.assertEqual([r["outside"] for r in got.rows], [0, 1, 2, 3, 4, 5])
        self.assertEqual([r["tier"] for r in got.rows][:2], ["foundation", None])            # no facts here: only what the graph says
        self.assertEqual(D.identity(got)["digest"], D.identity(self.g)["digest"])

    def test_a_count_the_edition_does_not_hold_is_not_a_zero(self):
        self.publish(outside=False)
        got = D.from_edition(self.home)
        self.assertEqual({r["outside"] for r in got.rows}, {None})
        self.assertIsNone(D.cmd_coverage(got, None)["references_outside_not_followed"])

    def test_what_the_graph_leaves_out_is_said(self):
        self.publish(population={"units_read": 1, "units_left_out": {"U": "failed"}}, layers={"exact": False, "limits": ["a selection"]})
        got = D.from_edition(self.home)
        self.assertEqual(D.standing(got), (False, ["1 units were not read, and their references are unknown", "a selection"]))

    def test_an_edition_without_a_graph_is_refused_with_the_reason(self):
        (self.home / "EDITION.json").write_text(json.dumps({"stages": {"graph": {"failed": "graph.py build failed (exit 1): no facts"}}}))
        with self.assertRaises(D.Refused) as e:
            D.from_edition(self.home)
        self.assertIn("publishes no graph", str(e.exception))
        self.assertIn("no facts", str(e.exception))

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


if __name__ == "__main__":
    unittest.main()
