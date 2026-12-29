#!/usr/bin/env python3
"""The experimental instruments on a small population made here: rooms (room.py, room_reader.py), source editing
(intervene.py), supposed settlements (premises.py) and the consolidation preview (preview.py).

    python3 CascadeMemory/consolidation/tests/experiments_test.py           (no Lean)
"""
import gzip
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import dependencies as D  # noqa: E402
import graph as G  # noqa: E402
import intervene as I  # noqa: E402
import measure as M  # noqa: E402
import premises as P  # noqa: E402
import preview as V  # noqa: E402
import room as R  # noqa: E402
import tree  # noqa: E402


def fact(name, module, kind="theorem", statement=(), proof=(), closure=None, sig=None, line=1, end=2, tier="research", **more):
    return {"name": name, "module": module, "kind": kind, "tier": tier, "file": module.replace(".", "/") + ".lean", "line": line, "end": end,
            "digests": {"statement": "s" + name, "closure": closure or "c" + name, "gloss": None}, "binders": [], "size": [3, 5],
            "refs": {"statement": list(statement), "proof": list(proof)}, "outside": [], "established": "proved" if kind == "theorem" else "-",
            "sig": sig or f"{name} : a statement about {' and '.join(statement) or 'nothing'}", **more}


A, B = "CascadeMemory.Zz.First", "CascadeMemory.Zz.Second"
FACTS = [
    fact("Zz.Base", A, "definition", sig="Zz.Base (n : Nat) : Prop", value="n = n"),
    fact("Zz.Parent", A, "definition", ["Zz.Base"], sig="Zz.Parent (n : Nat) : Prop", value="Base n ∧ Base n"),
    fact("Zz.Twin", B, "definition", ["Zz.Base"], closure="cZz.Parent", sig="Zz.Twin (n : Nat) : Prop", value="Base n ∧ Base n"),
    fact("Zz.child", A, "theorem", ["Zz.Base"], ["Zz.Parent"], sig="Zz.child (n : Nat) : Base n"),
    fact("Zz.grandchild", B, "theorem", ["Zz.Base"], ["Zz.child"]),
    fact("Zz.of_twin", B, "theorem", ["Zz.Twin"]),
    fact("Zz.apart", B, "theorem", ["Zz.Base"], doc="Holds without `Parent`.", sig="Zz.apart (n : Nat) : Base n → Base n"),
    fact("Zz.far", B, "theorem", ["Zz.Base"], ["Zz.apart"], doc="Uses only the base.", rests_on_open=["Zz.w1"], sig="Zz.far : Base 2"),
    fact("Zz.w1", B, "wanted", ["Zz.Base"], sig="Zz.w1 : Wanted"), fact("Zz.w2", B, "wanted", ["Zz.Base"], sig="Zz.w2 : Wanted"),
    fact("Zz.both", B, "theorem", ["Zz.Base"], rests_on_open=["Zz.w1", "Zz.w2"], sig="Zz.both : Base 1")]


def wanted(name, **k):
    return {"name": name, "statement": "S " + name, "state": "open", "undecided": [], **{x: [] for x in (
        "proves", "refutes", "assumes", "assumes_not", "conditional", "conditional_not", "equivalent", "equivalent_not")}, **k}


def member(name, tier="research", callers=None):
    return {"name": name, "tier": tier, "callers": callers or {}}


def edition(home, leads=None):
    for d in ("facts", "population", "index", "reasoning"):
        (home / d).mkdir(parents=True)
    (home / "facts/facts.jsonl").write_text("".join(json.dumps(r) + "\n" for r in FACTS))
    (home / "facts/wanted.json").write_text(json.dumps({"Zz.w1": wanted("Zz.w1", assumes=["Zz.far", "Zz.both"]), "Zz.w2": wanted("Zz.w2", assumes=["Zz.both"], assumes_not=["Zz.apart"])}))
    (home / "population/structure.jsonl").write_text("".join(json.dumps(
        {"name": r["name"], "kind": r["kind"], "stree": ["@", *(r["refs"]["statement"] or ["Nat"])], "value_refs": r["refs"]["proof"]}) + "\n" for r in FACTS) +
        json.dumps({"name": "Zz.far._proof_1", "kind": "theorem", "stree": ["@", "Nat"], "value_refs": ["Zz.Base", "Zz.apart"]}) + "\n" +
        json.dumps({"name": "Zz.apart._proof_1", "kind": "theorem", "stree": ["@", "Nat"], "value_refs": ["Zz.w2"]}) + "\n")
    base = {"standing": {"status": "not consolidated"}, "touch_files": [], "survivor": "Zz.Parent"}
    (home / "index/families.000.json").write_text(json.dumps({
        "D-1": {**base, "id": "D-1", "class": "definitional_copy", "members": [member("Zz.Parent", callers={"f": ["Zz.child"]}), member("Zz.Twin", callers={"g": ["Zz.of_twin"]})]},
        "S-1": {**base, "id": "S-1", "class": "special_case", "members": [member("Zz.apart"), member("Zz.far")]},
        "E-1": {**base, "id": "E-1", "class": "equivalence_proof", "standing": {"status": "foundation"}, "members": [member("Old.a", "foundation"), member("Old.b", "foundation")]}}))
    (home / "reasoning/leads.json").write_text(json.dumps(leads or {"meta": {"found": {"same_goal": 9}, "kept": {"same_goal": 2}}, "leads": [
        {"id": "1", "kind": "proved_inside", "names": ["Zz.child", "Zz.far"], "theorem": "Zz.child", "trial": {"result": "kernel", "size": [50, 20]}},
        {"id": "2", "kind": "proved_inside", "names": ["Zz.apart", "Zz.far"], "theorem": "Zz.apart", "trial": {"result": "kernel", "size": [50, 20]}},
        {"id": "3", "kind": "common_part", "names": ["Zz.apart", "Zz.far"], "trial": {"result": "refused", "why": "x"}}]}))
    (home / "EDITION.json").write_text(json.dumps({"revision": "f" * 40, "foundation_build": "b", "outputs": "o", "coverage": {"files": 2, "not_compiled": [], "left_out": 0}}))
    uses = {r["name"]: {**{n: 1 for n in r["refs"]["statement"]}, **{n: 4 for n in r["refs"]["proof"]}} for r in FACTS}
    uses["Zz.far"]["Zz.Base"] |= 32                 # `Zz.far._proof_1` names the base and `Zz.apart`, which the proof names itself
    uses["Zz.apart"]["Zz.w2"] = 32                  # only `Zz.apart._proof_1` names it
    publish_graph(home, [{"name": r["name"], "kind": r["kind"], "module": r["module"], "file": r["file"], "standing": "developing",
                          "sig": r["sig"], "outside": {"count": 0, "statement": []}, "uses": uses[r["name"]]} for r in FACTS])


def publish_graph(home, rows):
    """An edition's `graph/` of these rows, as graph.py writes one from a dump."""
    rows = sorted(rows, key=lambda r: r["module"])
    at = {r["name"]: i for i, r in enumerate(rows)}
    g = D.Graph([r["name"] for r in rows], [{} for _ in rows], [{at[n]: b for n, b in r["uses"].items()} for r in rows], {})
    about = {"population": {"units_read": 2, "units_left_out": {}}, "layers": {"exact": True, "read_from": "dump", "limits": []},
             "complete": True, "why_incomplete": [],
             "inputs": {"references": D.identity(g)["digest"], "facts.jsonl": tree.file_sha(home / "facts/facts.jsonl")}}
    G.write(home / "graph", G.compose(rows, "v", about))


class Rooms(unittest.TestCase):
    def setUp(self):
        self.td = tempfile.TemporaryDirectory()
        root = pathlib.Path(self.td.name)
        edition(root / "edition")
        self.was = (D.EDITION, R.ROOMS, D.freshness, D.load, tree.REPO, D.bound)
        D.EDITION, R.ROOMS = root / "edition", root / "rooms"
        D.freshness = lambda g: {"checkout_is_what_was_read": True}
        D.load = lambda where=None: D.from_edition(root / "edition")
        tree.REPO = root
        self.keys = {"tool": "1"}
        D.bound = lambda g, tools, **more: dict(self.keys)

    def tearDown(self):
        D.EDITION, R.ROOMS, D.freshness, D.load, tree.REPO, D.bound = self.was
        self.td.cleanup()

    def make(self, **spec):
        path = pathlib.Path(self.td.name) / "spec.json"
        path.write_text(json.dumps({"id": "r", "withhold": ["Zz.Parent"], **spec}))
        room, key = R.make(R.read_spec(path))
        return room, key, json.loads(gzip.decompress((room / "reader/table.json.gz").read_bytes()))

    def ask(self, room, *words):
        p = subprocess.run([sys.executable, "-I", "-B", str(room / "reader/room_reader.py"), *words], capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        return json.loads(p.stdout)

    def test_what_is_withheld_takes_its_copies_and_clients_with_it(self):
        room, key, doc = self.make()
        self.assertEqual({k: v.split(":")[0] for k, v in key["withheld"].items()},
                         {"Zz.Parent": "named", "Zz.Twin": "same content", "Zz.child": "client", "Zz.grandchild": "client", "Zz.of_twin": "client"})
        self.assertEqual({r["name"] for r in doc["declarations"]}, {"Zz.Base", "Zz.apart", "Zz.far", "Zz.w1", "Zz.w2", "Zz.both"})
        apart = next(r for r in doc["declarations"] if r["name"] == "Zz.apart")
        self.assertNotIn("doc", apart)                                      # it spoke of the withheld one
        self.assertEqual(key["blanked"], {"doc": 1})
        got = R.check("r", planted=True)
        self.assertTrue(got["clean"], got)
        self.assertTrue(got["planted_all_caught"], got["planted"])

    def test_a_room_says_when_it_no_longer_stands(self):
        self.make()
        self.assertEqual(R.check("r")["standing"], "current")
        self.keys = {"build": "2"}
        got = R.check("r")
        self.assertEqual((got["standing"], got["changed"]), ("stale", ["build", "tool"]))          # an absent key is a change

    def test_a_copy_left_in_is_reported(self):
        self.make(copies=False)
        got = R.check("r")
        self.assertFalse(got["clean"])
        self.assertIn(("another name for something withheld", "Zz.Twin", "Zz.Parent"), {tuple(x.values()) for x in got["leaks"]})

    def test_a_reader_sees_only_the_room(self):
        room, _, _ = self.make()
        self.assertEqual(self.ask(room, "search", "Parent")["count"], 0)
        self.assertEqual(self.ask(room, "used-by", "Zz.Base")["count"], 5)       # counted after withholding, not before
        self.assertEqual(self.ask(room, "landscape")["areas"][0]["most_used"], ["Zz.Base", "Zz.apart", "Zz.w2"])
        p = subprocess.run([sys.executable, "-I", "-B", str(room / "reader/room_reader.py"), "show", "Zz.Parent"], capture_output=True, text=True)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn('"found": false', p.stderr)
        self.assertEqual(R.fallback(room / "reader"), [])
        log = [json.loads(x) for x in (room / "reader/log.jsonl").read_text().splitlines()]
        self.assertEqual([x["asked"] for x in log][:3], ["search", "used-by", "landscape"])

    def test_stages_add_and_nothing_is_there_early(self):
        room, _, doc = self.make(stages=[{"statements": True}, {"docs": True}, {"proof_uses": True, "leads": True}], instruments=["list", "uses", "leads"])
        far = lambda d: next(r for r in d["declarations"] if r["name"] == "Zz.far")          # noqa: E731
        self.assertEqual((far(doc).get("doc"), far(doc)["uses"], "leads" in doc), (None, {"statement": ["Zz.Base"]}, False))
        self.assertIn("not among", subprocess.run([sys.executable, "-I", "-B", str(room / "reader/room_reader.py"), "leads"], capture_output=True, text=True).stderr)
        R.open_next("r")
        R.open_next("r")
        doc = json.loads(gzip.decompress((room / "reader/table.json.gz").read_bytes()))
        self.assertEqual((far(doc)["doc"], far(doc)["uses"]["proof"]), ("Uses only the base.", ["Zz.Base", "Zz.apart"]))
        self.assertEqual([x["names"] for x in doc["leads"]], [["Zz.apart", "Zz.far"]] * 2)       # the lead naming a client went whole
        self.assertTrue(R.check("r")["clean"])
        with self.assertRaises(SystemExit):
            R.open_next("r")
        with self.assertRaises(SystemExit):                                  # a room is not made over
            self.make()

    def test_neutral_names(self):
        room, key, doc = self.make(names="neutral", stages=[{"statements": True, "bodies": True, "proof_uses": True}])
        text = json.dumps(doc["declarations"])
        self.assertNotRegex(text, r"Zz|First|Second|apart")
        sigs = {r["name"]: r["sig"] for r in doc["declarations"]}
        self.assertEqual(sigs[key["names"]["Zz.apart"]], f"{key['names']['Zz.apart']} (n : Nat) : {key['names']['Zz.Base']} n → {key['names']['Zz.Base']} n")
        self.assertTrue(R.check("r", planted=True)["planted_all_caught"])

    def test_a_packed_reader_stands_alone(self):
        room, _, _ = self.make()
        with tempfile.TemporaryDirectory() as td:
            R.pack("r", pathlib.Path(td) / "reader.py")
            p = subprocess.run([sys.executable, "-I", "-B", "reader.py", "about"], cwd=td, capture_output=True, text=True)
            self.assertEqual(json.loads(p.stdout)["counts"], {"definition": 1, "theorem": 3, "wanted": 2})

    def test_a_use_only_generated_parts_make_is_a_use(self):
        g = D.load()
        bits = g.out[g.at["Zz.apart"]][g.at["Zz.w2"]]
        self.assertEqual(g.layers_of(bits), {"layers": ["proof"], "via": ["proof"]})
        bits = g.out[g.at["Zz.far"]][g.at["Zz.apart"]]                      # named by the theorem itself as well
        self.assertEqual(g.layers_of(bits), {"layers": ["proof"]})

    def test_supposing_a_settlement(self):
        home = D.EDITION
        r = P.settle("Zz.w1", "proved", home)
        self.assertEqual([x["name"] for x in r["now_without_it"]], ["Zz.far"])
        self.assertEqual([(x["name"], x["still_needs"]) for x in r["joint"]], [("Zz.both", ["Zz.w2"])])
        r = P.settle("Zz.w2", "refuted", home)
        self.assertEqual(([x["name"] for x in r["now_without_it"]], [x["name"] for x in r["would_say_nothing"]]), (["Zz.apart"], ["Zz.both"]))

    def test_a_trial_counts_each_step_and_never_a_missing_one(self):
        room, _, _ = self.make(names="neutral")
        key = R.home_of("r")[1]["names"]
        self.ask(room, "search", "statement")
        self.ask(room, "show", key["Zz.apart"])
        (room / "key/tries.jsonl").write_text(json.dumps({"elaborates": True, "verified": True, "uses": [key["Zz.apart"]], "secs": 2}) + "\n" +
                                              json.dumps({"elaborates": False}) + "\n" + json.dumps({"elaborates": True, "verified": False, "uses": [key["Zz.far"]]}) + "\n")
        at = pathlib.Path(self.td.name)
        (at / "plain.json").write_text(json.dumps({"consulted": ["Zz.apart"], "minutes": 9}))
        (at / "judged.json").write_text(json.dumps({"Zz.apart": True}))
        (at / "trial.json").write_text(json.dumps({"tasks": {"t": {"kind": "genuine reuse", "targets": ["Zz.apart", "Zz.child"]}, "f": {"kind": "false proposal", "targets": ["Zz.far"]}},
                                                   "arms": {"plain": {"record": "plain.json"}, "room": {"room": "r", "judged": "judged.json"}}}))
        r = M.report(at / "trial.json")
        self.assertEqual({k: r["arms"]["room"]["tasks"]["t"][k] for k in M.STEPS}, {"available": 1, "delivered": 1, "consulted": 1, "used": 1, "verified": 1, "beneficial": 1})
        self.assertEqual((r["arms"]["room"]["tasks"]["f"]["used"], r["arms"]["room"]["tasks"]["f"]["taken_in"]), (1, 0))
        self.assertEqual(r["differences"]["room less plain"]["t"], {"available": None, "delivered": None, "consulted": 0, "used": None, "verified": None, "beneficial": None})
        self.assertEqual((r["arms"]["room"]["cost"]["failed_tries"], r["kinds_of_task_missing"]), (2, ["exception", "transfer"]))
        self.assertIn("warning", r)

    def test_preview_counts_apart_and_repeats(self):
        body, rows, used = V.preview(D.EDITION)
        self.assertEqual(body["residuals"], {"same": 2, "free_to_merge": 1, "wait_on_the_foundation": 1, "affected_callers_of_the_free": 2, "declarations_the_free_would_delete": 1})
        self.assertEqual(body["distinctions"], {"special_case": 1})
        self.assertEqual(body["verified_reuse"]["by_result"], {"common_part: refused": 1, "proved_inside: kernel": 2})
        self.assertEqual(body["coverage"]["proof_leads_found_but_not_kept"], {"same_goal": 7})
        old = {**body, "families": rows}
        self.assertTrue(V.against(old, *V.preview(D.EDITION)[:2])["stands"])
        path = D.EDITION / "index/families.000.json"
        doc = json.loads(path.read_text())
        doc.pop("S-1")
        path.write_text(json.dumps(doc))
        r = V.against(old, *V.preview(D.EDITION)[:2])
        self.assertEqual((r["stands"], r["families"]["gone"]), (False, ["S-1"]))
        self.assertIn("defect", r)                                           # the edition's own identity did not change


TEXT = """import Mathlib.Order.Basic

namespace N
open Nat in
/-- One. -/
theorem one (n : Nat) (h : n = n := rfl) : -- := here
    n = n := by
  rfl

theorem two : True :=
  trivial

attribute [simp]
  two
end N"""


class Sources(unittest.TestCase):
    def source(self):
        return I.Source("N.lean", TEXT, [{"name": "N.one", "line": 5, "end": 8, "kind": "theorem"}, {"name": "N.two", "line": 10, "end": 11, "kind": "theorem"}])

    def test_where_a_proof_starts(self):
        for text, want in (("theorem a (x : Nat := 1) : x = x := rfl", "rfl"), ("/-- a := b theorem -/\ntheorem a : /- := -/ T := p", "p"),
                           ("theorem a : ∀ n : Nat, |n| = n\n  | 0 => x", " 0 => x"), ("lemma a : P where\n  x := 1", "\n  x := 1"), ('theorem a : f ":=" = 1 := q', "q")):
            at = I.statement_end(text)
            self.assertEqual(I.re.sub(r"^(:=|where|\|)", "", text[at:]).strip(" "), want.strip(" "), text)
        self.assertIsNone(I.statement_end("theorem a : T"))

    def test_lines_are_traced_through_every_change(self):
        f = self.source()
        out, src = f.render()
        self.assertEqual(out, TEXT)
        self.assertEqual((src[4], src[9], src[2]), (("decl", "N.one"), ("decl", "N.two"), ("line", 2)))
        f.ops["N.one"] = ""
        f.beside["N.two"][0].append("theorem new : True :=\n  trivial")
        f.imports.append("Mathlib.Order.Lattice")
        out, src = f.render()
        lines = out.split("\n")
        self.assertNotIn("open Nat in", lines)                               # it belonged to what was taken out
        self.assertEqual(lines[:2], ["import Mathlib.Order.Basic", "import Mathlib.Order.Lattice"])
        self.assertEqual(src[lines.index("theorem new : True :=")], ("beside", "N.two"))
        self.assertEqual(src[lines.index("theorem two : True :=")], ("decl", "N.two"))
        self.assertEqual(lines.index("theorem new : True :="), lines.index("theorem two : True :=") - 2)

    def test_a_command_is_taken_out_whole(self):
        f = self.source()
        at = TEXT.split("\n").index("  two")
        f.blank.update(f.command(at))
        self.assertEqual(f.render()[0].split("\n")[-2:], ["", "end N"])

    def test_a_result_cut_short_is_refused_in_words(self):
        with tempfile.TemporaryDirectory() as td:
            was, I.RUNS = I.RUNS, pathlib.Path(td)
            try:
                (I.RUNS / "cut").mkdir()
                (I.RUNS / "cut/RESULT.json").write_text('{"clients": [')
                with self.assertRaisesRegex(SystemExit, "not whole"):
                    I.finished("cut")
            finally:
                I.RUNS = was

    def test_specifications_are_refused_when_they_do_not_say_one_thing(self):
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / "s.json"
            for bad in ({"id": "A b", "edits": []}, {"id": "a", "edits": [{"withhold": "x", "with": "y"}]}, {"id": "a", "edit": []}, {"id": "a", "edits": [{"replace": "x"}]}):
                p.write_text(json.dumps(bad))
                with self.assertRaises(SystemExit):
                    I.read_spec(p)


if __name__ == "__main__":
    unittest.main()
