#!/usr/bin/env python3
"""intervene.py, premises.py and room.py with Lean, on a small tree whose dependencies are known.

    python3 CascadeMemory/consolidation/tests/intervene_test.py           (needs the Lean of the tools; a minute or two)

A checkout of the tools and of the fixture below is made in a scratch directory, compiled and read there, and every question is put to
that checkout.  Nothing of the corpus is read."""
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import intervene as I  # noqa: E402
import tree  # noqa: E402

FILES = {
    "Zz/Base.lean": """
import Mathlib.Tactic
namespace Zz
def Meets (R : Nat → Nat → Prop) (x y : Nat) : Prop := ∃ z, R x z ∧ R y z
theorem Meets.symm {R : Nat → Nat → Prop} {x y : Nat} (h : Meets R x y) : Meets R y x :=
  let ⟨z, a, b⟩ := h; ⟨z, b, a⟩
/-- The same statement, by another hand. -/
theorem turned {R : Nat → Nat → Prop} {x y : Nat} (h : Meets R x y) : Meets R y x := by
  obtain ⟨z, a, b⟩ := h
  exact ⟨z, b, a⟩
theorem small (n : Nat) (_h : 0 < n) : n ≤ n + 1 := by omega
theorem self (n : Nat) (_h : 0 < n) : Meets (· = ·) n n := ⟨n, rfl, rfl⟩
theorem hollow (n : Nat) (_a : n < 1) (_b : 1 < n) : n = 100 := by omega
theorem strict (a b : Nat) (h : a < b) (_k : a ≠ 7) : a ≤ b := by omega
end Zz
""",
    "Zz/Uses.lean": """
import CascadeMemory.Zz.Base
namespace Zz
theorem both {R : Nat → Nat → Prop} {x y : Nat} (h : Meets R x y) : Meets R y x ∧ Meets R x y := ⟨h.symm, h⟩
theorem back {R : Nat → Nat → Prop} {x y : Nat} (h : Meets R x y) : Meets R x y := (both h).2
/-- Does not need it: the search finds another way. -/
theorem searched {R : Nat → Nat → Prop} {x y : Nat} (h : Meets R x y) : Meets R y x ∨ x = 0 := by
  first | exact .inl (Meets.symm h) | exact .inl (turned h)
theorem apart (n : Nat) : Meets (· ≤ ·) n n := ⟨n, le_rfl, le_rfl⟩
attribute [local simp] Meets.symm
abbrev Pair (R : Nat → Nat → Prop) := {p : Nat × Nat // Meets R p.1 p.2}
end Zz
"""}


def tool(home, name, *args, ok=(0,)):
    env = {k: v for k, v in os.environ.items() if not k.startswith("CASCADE_CONSOLIDATION_")}
    p = subprocess.run([sys.executable, "-I", "-B", str(home / I.TOOLS / name), *map(str, args)], capture_output=True, text=True, cwd=home, env=env)
    if p.returncode not in ok:
        raise AssertionError(f"{name} {args}: exit {p.returncode}\n{p.stdout[-1500:]}\n{p.stderr[-3000:]}")
    return p.stdout


class WithLean(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        (tree.REPO / ".work").mkdir(exist_ok=True)
        cls.home = pathlib.Path(tempfile.mkdtemp(prefix="intervene-test-", dir=tree.REPO / ".work"))
        for p in HERE.parent.iterdir():
            if p.suffix in (".py", ".lean", ".json"):
                (cls.home / I.TOOLS).mkdir(parents=True, exist_ok=True)
                shutil.copyfile(p, cls.home / I.TOOLS / p.name)
        for rel in I.BESIDE:
            (cls.home / rel).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(tree.REPO / rel, cls.home / rel)
        for rel, text in FILES.items():
            (cls.home / "CascadeMemory" / rel).parent.mkdir(parents=True, exist_ok=True)
            (cls.home / "CascadeMemory" / rel).write_text(text)
        tool(cls.home, "tree.py", "build", "-j", "2", "--quiet")
        tool(cls.home, "finder.py", "dump", "-j", "2")

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.home, ignore_errors=True)

    def run_it(self, spec, how="run"):
        (self.home / "spec.json").write_text(json.dumps(spec))
        res = json.loads(tool(self.home, "intervene.py", how, "spec.json", "-j", "2", "--from", "dump"))
        full = json.loads((self.home / ".work/experiments" / res["id"] / "RESULT.json").read_text())
        return res, {r["name"]: r for r in full["clients"]}

    def test_what_becomes_of_each_client(self):
        res, by = self.run_it({"id": "gone", "edits": [{"withhold": "Zz.Meets.symm"}], "goals": ["Zz.back", "Zz.searched", "Zz.apart"]})
        self.assertEqual({n: r["state"] for n, r in by.items()}, {"Zz.both": "broken", "Zz.back": "kept", "Zz.searched": "kept"})
        self.assertEqual(by["Zz.back"]["given"], ["Zz.both"])
        self.assertEqual(by["Zz.searched"]["rerouted"], {"now": ["Zz.turned"], "no_longer": ["Zz.Meets.symm"]})
        self.assertIn("symm", by["Zz.both"]["messages"][0])
        self.assertEqual(res["goals"], {"Zz.back": "met if the broken theorems it rests on are repaired", "Zz.searched": "met",
                                        "Zz.apart": "untouched: it does not depend on what was changed"})
        self.assertEqual([(c["name"], c["used_by_clients"]) for c in res["guards"]["alternatives"]], [("Zz.turned", ["Zz.searched"])])
        self.assertEqual(len(res["guards"]["other_commands_taken_out"]), 1)              # the attribute that named it
        again = json.loads(tool(self.home, "intervene.py", "replay", "gone", "-j", "2", "--from", "dump"))
        self.assertEqual((again["standing"], again["outcome"]), ("current", "reproduced"))

    def test_a_result_says_when_it_no_longer_stands(self):
        res, _ = self.run_it({"id": "aging", "edits": [{"withhold": "Zz.both"}]})
        at = self.home / ".work/experiments/aging/RESULT.json"
        look = lambda: json.loads(tool(self.home, "intervene.py", "show", "aging", "--from", "dump"))          # noqa: E731
        self.assertEqual(look()["standing"], "current")
        program = self.home / I.TOOLS / "Dump.lean"
        was = program.read_text()
        program.write_text(was + "\n-- changed\n")
        try:
            now = look()
        finally:
            program.write_text(was)
        self.assertEqual((now["standing"], now["changed"]), ("stale", ["tool Dump.lean"]))
        doc = json.loads(at.read_text())
        doc["states"]["kept"] = 99
        at.write_text(json.dumps(doc))
        self.assertEqual(look()["standing"], "altered since it was written")

    def test_the_copy_can_go_too_and_automation_can_answer(self):
        res, by = self.run_it({"id": "both-gone", "edits": [{"withhold": "Zz.Meets.symm"}], "copies": "withhold", "attempt": True})
        self.assertEqual({n: r["state"] for n, r in by.items()}, {"Zz.both": "closed", "Zz.back": "kept", "Zz.searched": "closed"})
        self.assertEqual(res["guards"]["alternatives"], [])
        self.assertEqual(res["guards"]["kept_with_unexpected_axioms"], {})

    def test_a_repair_is_told_from_the_original(self):
        _, by = self.run_it({"id": "repaired", "edits": [{"withhold": "Zz.Meets.symm"}],
                             "repairs": [{"change": "Zz.both", "find": "h.symm", "put": "turned h"}]})
        self.assertEqual((by["Zz.both"]["state"], by["Zz.back"]["state"], "given" in by["Zz.back"]), ("changed by the spec", "kept", False))

    def test_a_changed_construction_restates_what_is_said_over_it(self):
        _, by = self.run_it({"id": "weaker", "edits": [{"change": "Zz.Meets", "find": "R x z ∧ R y z", "put": "R x z ∧ R z y"}]})
        self.assertEqual(by["Zz.Meets.symm"]["state"], "broken")
        self.assertEqual(by["Zz.apart"]["state"], "restated")
        self.assertEqual(by["Zz.Pair"]["state"], "restated")

    def test_what_cannot_be_stated_is_not_called_broken(self):
        _, by = self.run_it({"id": "no-def", "edits": [{"withhold": "Zz.Meets"}]})
        self.assertEqual({r["state"] for r in by.values()}, {"unstated"})

    def test_nothing_changed_changes_nothing(self):
        res, by = self.run_it({"id": "plain", "edits": [{"withhold": "Zz.Meets.symm"}]}, "control")
        self.assertEqual((res["control"]["differences"], len(by)), (0, 3))

    def test_variants_of_a_theorem(self):
        r = json.loads(tool(self.home, "premises.py", "vary", "Zz.small", "Zz.strict", "Zz.self", "Zz.hollow", "--file", "CascadeMemory/Zz/Base.lean", "--seconds", "5"))
        found = {(t["name"], v["variant"], v["about"]["premise"]): v.get("counterexample") for t in r["theorems"] for v in t["variants"]}
        got = {(t["name"], v["variant"], v["about"]["premise"]): (v["state"], v["about"]["this_proof_uses_it"]) for t in r["theorems"] for v in t["variants"]}
        self.assertEqual({t["name"]: t["vacuous"] for t in r["theorems"]}, {"Zz.small": False, "Zz.strict": False, "Zz.self": False, "Zz.hollow": True})
        self.assertEqual({got[("Zz.hollow", "without", p)][0] for p in ("n < 1", "1 < n")}, {"refuted"})          # each looks needed
        self.assertEqual(got[("Zz.small", "without", "0 < n")], ("proved", False))
        self.assertEqual(got[("Zz.small", "converse", "0 < n")][0], "refuted")
        self.assertEqual(got[("Zz.self", "without", "0 < n")], ("proved", False))          # by opening `Meets`
        self.assertEqual(got[("Zz.strict", "without", "a < b")], ("refuted", True))
        self.assertEqual(found[("Zz.strict", "without", "a < b")], ["1", "0"])
        self.assertEqual(got[("Zz.strict", "without", "a ≠ 7")], ("proved", False))
        self.assertEqual(got[("Zz.strict", "converse", "a < b")][0], "refuted")


if __name__ == "__main__":
    unittest.main()
