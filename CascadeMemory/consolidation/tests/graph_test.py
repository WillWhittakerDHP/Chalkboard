#!/usr/bin/env python3
"""graph.py on a small population: both directions, layers, gaps that are said, and a masked view that holds only what its reader has.

    python3 CascadeMemory/consolidation/tests/graph_test.py           (no Lean)
"""
import gzip
import json
import pathlib
import random
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import dependencies as D  # noqa: E402
import graph as G  # noqa: E402

# name, kind, tier, module, line, uses
POP = [("Cascade.Pan.Pot", "structure", "foundation", "Cascade.Pan", 1, {}),
       ("Cascade.Pan.full", "definition", "foundation", "Cascade.Pan", 5, {"Cascade.Pan.Pot": 1}),
       ("Cascade.Stove.heats", "theorem", "research", "CascadeMemory.Stove.Heat", 1, {"Cascade.Pan.full": 5, "Cascade.Stove.lit": 4}),
       ("Cascade.Stove.lit", "theorem", "research", "CascadeMemory.Stove.Heat", 9, {"Cascade.Pan.Pot": 32}),
       ("Cascade.Stove.secret", "theorem", "research", "CascadeMemory.Stove.Hidden", 2, {"Cascade.Stove.lit": 4}),
       ("Cascade.Stove.asked", "wanted", "research", "CascadeMemory.Stove.Open", 2, {"Cascade.Pan.full": 1})]


def graph(left=None):
    names = [p[0] for p in POP]
    rows = [{"kind": "definition" if k == "wanted" else k, "module": m, "file": m.replace(".", "/") + ".lean", "tier": t, "line": n, "end": n + 1,
             "outside": 2, "digest": "d" + x, "private": False} for x, k, t, m, n, _ in POP]
    return D.Graph(names, rows, [{names.index(y): b for y, b in u.items()} for *_, u in POP],
                   {"from": "dump", "layers": "exact", "units": 5, "units_left_out": left or {}, "foundation": "f"})


class Views(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.d = pathlib.Path(self.tmp.name)
        self.facts = self.d / "facts"
        self.facts.mkdir()
        self.write_facts(POP)
        (self.facts / "wanted.json").write_text(json.dumps({"Cascade.Stove.asked": {"state": "open", "statement": "∀ p, full p", "assumes": []}}))
        (self.facts / "headers.json").write_text(json.dumps({"CascadeMemory/Stove/Heat.lean": "# Heating\nA pot on a stove."}))
        self.load, D.load = D.load, lambda where=None: self.g
        self.addCleanup(setattr, D, "load", self.load)
        self.fresh, D.freshness = D.freshness, lambda g: {"checkout_is_what_was_read": True}
        self.addCleanup(setattr, D, "freshness", self.fresh)
        self.imports, G.imports_of = G.imports_of, lambda dump: {
            "CascadeMemory.Stove.Heat": {"inside": ["Cascade.Pan"], "outside": ["Mathlib.Order.Basic"]}, "CascadeMemory.Bare": {"inside": [], "outside": []}}
        self.addCleanup(setattr, G, "imports_of", self.imports)
        self.g = graph()

    def write_facts(self, pop):
        (self.facts / "facts.jsonl").write_text("".join(json.dumps({"name": n, "kind": k, "sig": None if n.endswith("lit") else n + " : Stated", "established":
            "proved" if k == "theorem" else "-", "outside": ["Set"], "doc": "What it says."}) + "\n" for n, k, *_ in pop))

    def made(self, name="out"):
        G.build(self.facts, self.d / name, "somewhere", log=lambda m: None)
        return {p.relative_to(self.d / name).as_posix(): json.loads(p.read_text()) for p in (self.d / name).rglob("*.json")}

    def test_both_directions_and_layers(self):
        f = self.made()
        self.assertEqual(G.check(self.d / "out"), [])
        names = f["names.json"]["names"]
        rows = {x["name"]: x for k, v in f.items() if k.startswith("m/") for x in v["declarations"]}
        self.assertEqual([rows[n]["id"] for n in names], list(range(len(POP))))
        use = lambda n: {names[j]: b for j, b in rows[n]["uses"]}          # noqa: E731
        self.assertEqual(use("Cascade.Stove.heats"), {"Cascade.Pan.full": 5, "Cascade.Stove.lit": 4})          # one inside its own module
        self.assertEqual({names[i]: b for i, b in rows["Cascade.Stove.lit"]["used_by"]}, {"Cascade.Stove.heats": 4, "Cascade.Stove.secret": 4})
        self.assertEqual([rows[n]["standing"] for n in ("Cascade.Pan.full", "Cascade.Stove.lit", "Cascade.Stove.asked")], ["adopted", "developing", "wanted"])
        self.assertEqual(rows["Cascade.Stove.asked"]["wanted"]["state"], "open")
        c = f["manifest.json"]["counts"]
        self.assertEqual((c["edges"], c["edges_by_layer"]["generated_proof"], c["edges_by_layer"]["generated_only"]), (6, 1, 1))
        m = f["modules.json"]
        ix = [x["name"] for x in m["modules"]]
        self.assertIn([ix.index("CascadeMemory.Stove.Heat"), ix.index("Cascade.Pan"), 1, 0, 1, 1], m["links"])
        self.assertEqual(m["imports"], [[ix.index("CascadeMemory.Stove.Heat"), ix.index("Cascade.Pan")]])
        self.assertEqual(m["modules"][ix.index("CascadeMemory.Stove.Heat")]["title"], "Heating")

    def test_every_edge_at_once_and_words(self):
        f = self.made()
        rows = {x["id"]: x for k, v in f.items() if k.startswith("m/") for x in v["declarations"]}
        for i, row in enumerate(f["uses.json"]["uses"]):
            j, read = 0, []
            for step, b in zip(row[::2], row[1::2]):
                j += step
                read.append([j, b])
            self.assertEqual(read, rows[i]["uses"])
        heat = [m["name"] for m in f["modules.json"]["modules"]].index("CascadeMemory.Stove.Heat")
        self.assertEqual(f["words.json"]["words"]["stove"], [heat])                                             # from the opening comment, by steps
        self.assertEqual(f["words.json"]["words"]["says"], [0, 1, 1, 1])                                        # and from the docstrings of every module
        p = self.d / "out" / "uses.json"
        doc = json.loads(p.read_text())
        doc["uses"][1] = []
        files = json.loads((self.d / "out/files.json").read_text())
        p.write_bytes(G.packed(doc))
        files["files"]["uses.json"][1] = G.tree.file_sha(p)
        (self.d / "out/files.json").write_bytes(G.packed(files))
        self.assertEqual(G.check(self.d / "out"), ["1 edges of uses.json and of the modules differ"])

    def test_module_comments(self):
        base = self.d / "lean"
        (base / "Cascade").mkdir(parents=True)
        (base / "Cascade/Pan.lean").write_text("/-!\n# Pans\n-/\n/-- not this -/\n\n/-! ## Full\nof water -/\n")
        src = G.Sources(base)
        self.assertEqual(src.comments("Cascade:NATIVE/LEAN/Cascade/Pan.lean"), [[1, "# Pans"], [6, "## Full\nof water"]])
        self.assertEqual(src.comments("Cascade:NATIVE/LEAN/Cascade/Gone.lean"), [])
        rows = [{"name": "Cascade.Pan.Pot", "kind": "structure", "module": "Cascade.Pan", "file": "f", "standing": "adopted", "uses": {}}]
        m = G.compose(rows, "v", {}, {"f": "# Pans"}, None, {"f": [[6, "## Full\nof water"]]})
        self.assertEqual((m["m/0.json"]["header"], m["m/0.json"]["notes"], m["words.json"]["words"]["water"]), ("# Pans", [[6, "## Full\nof water"]], [0]))

    def test_what_is_missing_is_said(self):
        f = self.made()
        lit = next(x for k, v in f.items() if k.startswith("m/") for x in v["declarations"] if x["name"].endswith("lit"))
        self.assertEqual(lit["missing"], ["statement", "text"])
        self.assertEqual(f["manifest.json"]["missing"], {"definition value": 1, "modules without a declaration": 1, "statement": 1, "text": 6})
        self.assertTrue(f["manifest.json"]["complete"])
        self.g = graph({"research:X": "failed"})
        m = self.made()["manifest.json"]
        self.assertFalse(m["complete"])
        self.assertIn("1 units were not read", m["why_incomplete"][0])
        D.freshness = lambda g: {"checkout_is_what_was_read": False}
        self.assertIn("left out", self.made()["manifest.json"]["why_incomplete"][-1])
        self.assertFalse(G.Sources(None, corpus=False).file("CascadeMemory/consolidation/README.md"))
        D.freshness = lambda g: {"checkout_is_what_was_read": True}
        self.g = graph()
        self.write_facts(POP[1:])
        m = self.made()["manifest.json"]
        self.assertEqual((m["complete"], m["population"]["declarations_without_facts"]), (False, ["Cascade.Pan.Pot"]))
        G.imports_of = lambda dump: None
        f = self.made()
        self.assertIsNone(f["modules.json"]["imports"])
        self.assertIn("import edges", f["manifest.json"]["missing"])

    def test_the_same_twice_another_view_after_a_change_and_no_hand_edit(self):
        a, b = self.made("a"), self.made("b")
        self.assertEqual(a, b)
        self.assertEqual({v["view"] for v in a.values()}, {a["manifest.json"]["view"]})
        self.g = graph()
        self.g.out[0][5] = 4
        self.assertNotEqual(self.made("c")["manifest.json"]["view"], a["manifest.json"]["view"])
        p = self.d / "a/m/0.json"
        p.write_text(p.read_text().replace("Stated", "stated"))
        (self.d / "a/m/99.json").write_text("{}")
        self.assertEqual(len(G.check(self.d / "a")), 2)

    def test_the_text_is_the_declarations_own_lines(self):
        (self.d / "Pan.lean").write_text("import Pot\ntwo\nthree\n")
        (self.d / "Pot.lean").write_text("import Mathlib.Order.Basic\n")
        src = G.Sources(self.d)
        files = {"Pan": "Cascade:NATIVE/LEAN/Pan.lean", "Pot": "Cascade:NATIVE/LEAN/Pot.lean"}
        self.assertEqual(src.imports(files), {"Pan": {"inside": ["Pot"], "outside": []}, "Pot": {"inside": [], "outside": ["Mathlib.Order.Basic"]}})
        self.assertIsNone(src.imports({**files, "Gone": "Cascade:NATIVE/LEAN/Gone.lean"}))
        of = src.text
        self.assertEqual(of({"file": "Cascade:NATIVE/LEAN/Pan.lean", "line": 2, "end": 3}), "two\nthree")
        self.assertIsNone(of({"file": "Cascade:NATIVE/LEAN/Gone.lean", "line": 2, "end": 3}))

    def test_groups_nest_and_the_largest_are_placed(self):
        placed, G.PLACED = G.PLACED, 1
        self.addCleanup(setattr, G, "PLACED", placed)
        f = self.made()["groups.json"]["groupings"]
        by = {x["id"]: x for x in f}
        for x in f:
            self.assertEqual([g["size"] for g in x["groups"]], sorted((x["of"].count(k) for k in range(len(x["groups"]))), reverse=True))
            self.assertEqual(["x" in g for g in x["groups"]], [k == 0 for k in range(len(x["groups"]))])
            inner = by.get(x.get("finer"))
            if inner:
                self.assertEqual(len(set(zip(inner["of"], x["of"]))), len(inner["groups"]))
        self.assertEqual({x["basis"] for x in f}, {"module names", "references"})

    def test_a_masked_view_holds_only_its_readers_table(self):
        keep = [n for n, *_ in POP if n not in ("Cascade.Stove.secret", "Cascade.Stove.asked")]
        table = {"note": "This is a selection.", "shown": {"layers": ["statement", "body"]}, "declarations": [
            {"name": n, "kind": k, "module": m, "sig": n + " : Stated", "uses": {"statement": [x for x, b in u.items() if b & 1], "body": []}}
            for n, k, _, m, _, u in POP if n in keep]}
        (self.d / "table.json.gz").write_bytes(gzip.compress(json.dumps(table).encode()))
        G.build_room(self.d / "table.json.gz", self.d / "masked", log=lambda m: None)
        self.assertEqual(G.check(self.d / "masked"), [])
        text = "".join(p.read_text() for p in (self.d / "masked").rglob("*.json"))
        for gone in ("secret", "Hidden", "Stove.asked", "Heating", "units_left_out"):
            self.assertNotIn(gone, text)
        m = json.loads((self.d / "masked/manifest.json").read_text())
        self.assertEqual((m["population"]["masked"], m["complete"], m["layers"]["shown"], m["counts"]["edges_by_layer"]["proof"]),
                         (True, False, ["statement", "definition"], 0))
        leak = {**table, "declarations": [*table["declarations"], {"name": "Cascade.Stove.secret", "kind": "theorem", "module": "CascadeMemory.Stove.Hidden"}]}
        (self.d / "leak.json.gz").write_bytes(gzip.compress(json.dumps(leak).encode()))          # the control: a planted leak does show
        G.build_room(self.d / "leak.json.gz", self.d / "leaking", log=lambda m: None)
        self.assertIn("secret", "".join(p.read_text() for p in (self.d / "leaking").rglob("*.json")))


class Clusters(unittest.TestCase):
    def test_two_knots_joined_by_a_thread(self):
        r = random.Random(1)
        edges = [(i + k, j + k) for k in (0, 20) for i in range(20) for j in range(i) if r.random() < 0.5] + [(25, 3)]
        top = G.clusters(40, edges)[-1]
        self.assertEqual((len(set(top[:20])), len(set(top[20:])), len(set(top))), (1, 1, 2))
        self.assertEqual(G.clusters(40, edges), G.clusters(40, edges))
        self.assertEqual(G.clusters(3, []), [])


if __name__ == "__main__":
    unittest.main()
