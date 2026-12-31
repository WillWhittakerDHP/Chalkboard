"""Exact dependency calculations and caller-visible navigation, with no running services."""
import json
import math
import shutil
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
SERVER = ROOT / "CascadeServer"
sys.path.insert(0, str(SERVER / "gateway"))
from cascade_gateway import contracts, core as C, guide, map_index as I, maps, procedures, structure_map  # noqa: E402


class Index(unittest.TestCase):
    def test_routes(self):
        parents = {"client": ["a", "a", "b"], "a": ["leaf", "leaf"], "b": ["leaf"], "leaf": []}
        exact = I.rows(parents)
        self.assertEqual(exact["client"], {"score": 4, "depth": 2,
                                           "exponents": {"client": 1, "a": 1, "b": 1, "leaf": 2}})
        repeated = I.rows(parents, repeated=True)
        self.assertEqual(repeated["client"], {"score": 8, "depth": 2,
                                              "exponents": {"client": 1, "a": 2, "b": 1, "leaf": 5}})
        for k in parents:
            self.assertEqual(exact[k]["exponents"], I.forward(k, parents))
        # Every subset of the intermediate vertices gives one path to the first.
        dense = {n: list(range(n)) for n in range(71)}
        last = I.rows(dense)[70]
        self.assertEqual(last["score"], 2**70 - 1)
        self.assertEqual(last["exponents"][0], 2**69)
        self.assertEqual(last["exponents"], I.forward(70, dense))

    def test_unknowns_and_cycles(self):
        parents = {"a": ["b"], "b": ["a"], "loop": ["loop"], "uses_loop": ["a", "root"],
                   "gap": ["missing"], "uses_gap": ["gap"], "root": [], "ok": ["root"]}
        rows = I.rows(parents)
        self.assertEqual(rows.keys(), parents.keys())
        self.assertEqual(rows["ok"]["score"], 1)
        for k in parents.keys() - {"ok", "root"}:
            self.assertIsNone(rows[k], k)
            self.assertIsNone(I.forward(k, parents), k)

    def test_products_and_statistics(self):
        primes = {"x": 2, "y": 3, "z": 5}
        with self.assertRaises(ValueError):
            I.labels(primes, lambda k: 2)
        a, b = {"x": 2, "y": 1}, {"x": 1, "z": 1}
        contrast = I.contrast(a, b, primes)
        self.assertEqual(contrast["gcd"], {"x": 1})
        self.assertEqual(contrast["lcm"], {"x": 2, "y": 1, "z": 1})
        self.assertEqual(contrast["left"], {"x": 1, "y": 1})
        self.assertEqual(contrast["right"], {"z": 1})
        self.assertEqual(contrast["dot"], 2)
        self.assertFalse(contrast["x_divides_y"])
        self.assertTrue(I.contrast(a, contrast["lcm"], primes)["x_divides_y"])
        self.assertAlmostEqual(contrast["log2_product"], math.log2(12))
        summary = I.stats(a, 3)
        self.assertEqual((summary["positive"], summary["zero"]), (2, 1))
        self.assertEqual((summary["mean_positive"], summary["mean_padded"]), (1.5, 1))
        self.assertEqual((summary["variance_positive"], summary["variance_padded"]), (0.25, 2/3))
        digits = I.address(a, primes, 2, 4)
        self.assertEqual(digits, [0, 0, 1, 1])
        self.assertEqual(I.prefix(digits, I.address(b, primes, 2, 4)), 1)
        self.assertEqual(I.prefix(digits, digits[:2]), 2)

    def test_sampled_cuts_checked_on_whole_population(self):
        probes = {"half": dict(zip("abcd", "0011")), "alternate": dict(zip("abcd", "0101")),
                  "constant": dict.fromkeys("abcd", "x")}
        for size in [None, 1]:
            chosen, cells = I.cuts("abcd", probes, budget=2, seed=12, sample=size)
            self.assertCountEqual(chosen, ["half", "alternate"])
            self.assertCountEqual(cells, [frozenset(k) for k in "abcd"])

    def test_conditional_priority(self):
        """After each early return, later choices need that particular exit not to fire."""
        with tempfile.TemporaryDirectory() as tmp:
            server = Path(tmp) / "CascadeServer"
            app = server / "gateway/cascade_gateway/app.py"
            app.parent.mkdir(parents=True)
            (server / "config").mkdir()
            (server / "config/surface.json").write_text('{"tools": {}, "rest": {}, "services": {}}')
            totals = []
            for order, winner in [("abcd", "a"), ("bcd", "b"), ("cbd", "c"), ("bdc", "b")]:
                choices = [f"    if {k}: return '{k}'" for k in order]
                app.write_text("\n".join(["def decide(a,b,c,d):", *choices, "    try: check()",
                                          "    except ValueError: return None"]))
                units = structure_map.build(Path(tmp))
                terms = structure_map.conditions(units)
                exits = {k: order[v["span"][0] - 2] for k, v in units.items()
                         if v["kind"] == "Return" and v["span"][0] <= len(order) + 1}
                prior = {}
                for key, name in exits.items():
                    parent, = [e["target"] for e in terms[key] if e["kind"] == "within"]
                    prior[name] = {exits[e["target"]] for e in terms[parent] if e.get("when") == "not-taken"}
                self.assertEqual([k for k in prior if not prior[k]], [winner])
                self.assertEqual(prior, {k: set(order[:i]) for i, k in enumerate(order)})
                totals.append(Counter(e["kind"] for v in units.values() for e in v["edges"]))
                edges = {k: [e["target"] for e in v["edges"]] for k, v in units.items()}
                unknown = {k for k, v in units.items() if v.get("reason") == "exception-flow"}
                self.assertTrue(any(e.get("when") == "caught" for row in terms.values() for e in row))
                self.assertEqual(I.exclusions(edges, set(), unknown)["py:app.decide"], "unknown")
            self.assertEqual(totals[1:], [totals[1]] * 3)

    def test_repair(self):
        def unit(*parents, source="rules", body="body"):
            return {"source": source, "digest": maps.digest(body),
                    "edges": [maps.link(p, "requires") for p in parents]}

        def plane(graph):
            return {k: [e["target"] for e in v["edges"] if e["kind"] == "requires"] for k, v in graph.items()}

        old = {"base": unit(), "exception": unit(), "rule": unit("base"), "caller": unit("rule"),
               "client": unit("caller"), "other": unit("base")}
        prior = I.rows(plane(old))
        conditional = unit("base")
        conditional["edges"].append(maps.link("exception", "see also", condition="if rejected"))
        for edit, changed in [
            ("body", unit("base", body="new body")),
            ("move", unit("base", source="other page")),
            ("conditional", conditional),
            ("exception", unit("base", "exception")),
            ("cycle", unit("caller")),
            ("deletion", None),
        ]:
            with self.subTest(edit=edit):
                new = dict(old, rule=changed)
                if changed is None:
                    del new["rule"]
                fixed, stale = I.repair(old, new, prior, plane)
                self.assertEqual(stale, {"rule", "caller", "client"})
                self.assertEqual(fixed, I.rows(plane(new)))
                self.assertIs(fixed["other"], prior["other"])
                self.assertIsNot(fixed["client"], prior["client"])
                restored, again = I.repair(new, old, fixed, plane)
                self.assertEqual(again, stale)
                self.assertEqual(restored, prior)
        # A conditional link invalidates its users even outside the mandatory scoring plane.
        before = dict(old, rule=conditional)
        after = dict(before, exception=unit(body="changed"))
        self.assertEqual(I.affected(before, after), {"exception", "rule", "caller", "client"})
        trace = maps.navigate(before, "rule")
        self.assertEqual(trace["routes"], prior["rule"])
        self.assertEqual(trace["links"][1]["condition"], "if rejected")


def contract(name, phrase, verify=None):
    return {"cost": "cheap", "reads": name, "writes": "nothing", "parameters": [],
            "occasion": [phrase], "verify": verify or name}


class Visibility(unittest.IsolatedAsyncioTestCase):
    def test_mathematics(self):
        rows = {"claim": {"file": "T.lean", "line": 2, "refs": {"proof": ["lemma"]}},
                "lemma": {"file": "T.lean", "line": 1}}
        corpus = maps.facts.Facts(Path("."), {}, rows, {})
        principal = C.Principal("reader", "reader", ["memory", "inspect"])
        items = {"inspect_definition": {}, "trace_dependencies": {}}
        with patch.object(maps, "verified", return_value=None), patch.object(maps.facts, "served", return_value=corpus) as read:
            self.assertIsNone(maps.view(principal, {}, {}, "lead", "mathematics", "claim", {}, {}))
            read.assert_not_called()
            direct = maps.view(principal, {}, {}, "lead", "mathematics", "claim", items, {})
            self.assertFalse(direct["complete"])
            self.assertTrue(direct["loss"])
            self.assertEqual(direct["links"][0]["provenance"], "written summary")
            self.assertEqual(direct["links"][0]["target"], "lemma")
            reverse = maps.view(principal, {}, {}, "lead", "mathematics-users", "lemma", items, {})
            self.assertEqual(reverse["links"][0]["target"], "claim")
            self.assertEqual(reverse["links"][0]["kind"], ["proof"])

    def test_collaboration_is_personal(self):
        assignment = {"phase": "A", "state": "open", "participants": ["other"]}
        who = {"participant_id": "reader"}
        with patch.object(maps, "verified", return_value=None):
            def view():
                return maps.view(None, assignment, who, "critic", "collaboration", None,
                                 {"commission_status": {}, "workspace_list": {}}, {})
            trace = view()
            self.assertEqual(trace["id"], "reader")
            self.assertNotIn("other", json.dumps(trace))
            assignment["participants"].clear()
            self.assertEqual(view(), trace)
            limited = maps.view(None, assignment, who, "critic", "collaboration", None, {}, {})
            self.assertEqual(limited["links"], [])

    def test_priority(self):
        phrases = ["one two three four five", "one two three four", "one two three", "one two", "one"]
        entries = {k: contract(k, phrase) for k, phrase in zip("abcde", phrases)}
        self.assertEqual(contracts.rank(phrases[0], entries), list("abcde"))
        del entries["a"]
        for left, right, expected in [("b", "b", "bcde"), ("b", "c", "cbde"), ("d", "e", "bced")]:
            changed = {k: dict(v) for k, v in entries.items()}
            changed[left]["occasion"], changed[right]["occasion"] = entries[right]["occasion"], entries[left]["occasion"]
            self.assertCountEqual([v["occasion"][0] for v in changed.values()], phrases[1:])
            self.assertEqual(contracts.rank(phrases[0], changed), list(expected))

    def test_exclusions_and_prime_control(self):
        graph = {"rare": [], "common": [], "barred": [], "alias": ["barred"], "merge": ["rare", "alias"],
                 "dynamic": [], "indirect": ["dynamic"], "partial": ["missing"]}
        status = I.exclusions(graph, {"barred"}, {"dynamic"})
        self.assertEqual({k for k, v in status.items() if v == "barred"}, {"barred", "alias", "merge"})
        self.assertEqual({k for k, v in status.items() if v == "unknown"}, {"dynamic", "indirect", "partial"})
        eligible = {k: contract(k, "tie") for k in graph if status[k] == "eligible"}
        units = maps.project(eligible, {})
        self.assertIsNone(maps.navigate(units, "tool:merge"))
        self.assertEqual(maps.navigate(units, "tool:rare")["id"], "tool:rare")
        primes = {"common": 2, "rare": 3}
        shuffled = I.labels(eligible, primes.get, shuffle=1)
        self.assertNotEqual(shuffled, primes)
        for labels in (primes, shuffled):
            entries = {k: dict(v, prime=labels[k]) for k, v in eligible.items()}
            self.assertEqual(contracts.rank("tie", entries), ["common", "rare"])

    async def test_invisible_edit(self):
        entries = {k: contract(k, "phrase", "alpha") for k in ("alpha", "beta", "gamma", "aardvark")}
        entries["rare"] = contract("rare", "phrase")
        tools = [SimpleNamespace(name=k, parameters={}, description=k) for k in entries]
        server = SimpleNamespace(_tool_manager=SimpleNamespace(list_tools=lambda: tools))
        principal = C.Principal("reader", "reader", ["memory"])
        binding = ({"id": "A1", "phase": "A"}, "lead", "brief")

        async def ask(**kwargs):
            args = dict(commission="A1", participant_id="lead", need=None, object=None, capability=None,
                        role=None, phase=None, section=None, more=None, previous=None)
            return await guide.preview(principal, server, lambda k: "source" if k == "aardvark" else "any",
                                       **(args | kwargs))

        with (
            patch.object(guide, "assignment", return_value=binding),
            patch.object(guide, "register", return_value=entries),
            patch.object(guide.ED, "stamp", return_value={"state": "served"}),
            patch.object(guide.asyncio, "to_thread", side_effect=lambda fn, *args: fn(*args)),
            patch.object(procedures, "catalog", return_value={}),
            patch.object(maps, "verified", return_value=None),
        ):
            first = await ask(need="phrase")
            last = await ask(need="phrase", more=first["more"])
            reverse = await ask(section="map:capabilities-users", object="alpha")
            self.assertEqual([e["do"]["tool"] for e in first["options"]], ["alpha", "beta", "gamma"])
            self.assertEqual([e["do"]["tool"] for e in last["options"]], ["rare"])
            self.assertFalse(reverse["trace"]["more_links"])
            self.assertEqual(len(reverse["trace"]["links"]), 3)
            self.assertEqual((await ask(section="map:capabilities", object="aardvark"))["state"], "no match")
            entries["aardvark"] = contract("aardvark", "unrelated", "rare")
            self.assertEqual(await ask(need="phrase"), first)
            self.assertEqual(await ask(need="phrase", more=first["more"]), last)
            self.assertEqual(await ask(section="map:capabilities-users", object="alpha"), reverse)
            self.assertEqual((await ask(capability="rare"))["options"], last["options"])
            entries["rare"]["verify"] = "alpha"
            args = dict(section="map:capabilities-users", object="alpha")
            page = await ask(**args)
            self.assertTrue(page["not_shown"])
            del entries["aardvark"]
            self.assertEqual(page, await ask(**args))
            fourth = await ask(**args, more=page["more"])
            self.assertEqual([v["target"] for v in fourth["trace"]["links"]], ["tool:rare"])
            entries["beta"]["verify"] = "beta"
            self.assertEqual((await ask(**args, more=page["more"]))["state"], "restart")
            self.assertNotEqual(page["trace"]["view_digest"], (await ask(**args))["trace"]["view_digest"])


class Installation(unittest.TestCase):
    def test_generated_set(self):
        self.addCleanup(maps.verified.cache_clear)
        self.addCleanup(procedures.catalog.cache_clear)
        with tempfile.TemporaryDirectory() as tmp, patch.object(procedures, "GATEWAY", Path(tmp)):
            gateway = Path(tmp)
            (gateway / "COMMIT").write_text("a" * 40)
            surface = gateway / "surface.json"
            shutil.copyfile(SERVER / "config/surface.json", surface)
            (gateway / "procedures.json").write_bytes(procedures._encoded(procedures._bundle(ROOT, gateway)))
            maps.generate(ROOT, gateway)
            procedures.catalog.cache_clear()
            maps.verified.cache_clear()
            bundle = maps.verified()
            catalog = procedures.catalog()
            tools = json.loads(surface.read_bytes())["tools"]
            self.assertEqual(bundle["tools"].keys(), {"tool:" + k for k in tools})
            self.assertEqual(bundle["primes"].keys(), bundle["tools"].keys() | catalog.keys())
            self.assertEqual(bundle["generator"], structure_map.VERSION)
            items = {"lab_status": tools["lab_status"]}
            units = maps.project(items, catalog, bundle)
            trace = maps.navigate(units, "role:critic")
            for key in ("role:critic", "tool:lab_status"):
                wire = json.loads(json.dumps(maps.navigate(units, key)), parse_int=float)
                self.assertEqual(wire["prime"], str(bundle["primes"][key]))
            self.assertEqual(trace["digest"], catalog["role:critic"]["digest"])
            self.assertEqual(trace["routes"]["exponents"],
                             {"role:critic": 1, "conditions": 1, "recovery": 1, "safeguards": 1, "answer": 1,
                              "specialists": 1, "disposition": 1, "visibility": 1, "search-limits": 1})
            with self.assertRaises(ValueError):
                maps.project({"lab_status": dict(items["lab_status"], cost="heavy")}, catalog, bundle)
            path = gateway / "navigation.json"
            record = json.loads(path.read_bytes())
            for field in ("digest", "revision", "procedures", "version"):
                with self.subTest(field=field):
                    data = bundle if field == "digest" else {**bundle, field: "wrong"}
                    checksum = "wrong" if field == "digest" else maps.digest(data)
                    path.write_text(json.dumps({**record, "data": data, "digest": checksum}))
                    maps.verified.cache_clear()
                    with self.assertRaises(C.GatewayError):
                        maps.view(None, {}, {}, "lead", "capabilities", "lab_status", items, catalog)


if __name__ == "__main__":
    unittest.main()
