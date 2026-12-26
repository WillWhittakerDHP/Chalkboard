#!/usr/bin/env python3
"""One set of compiled Lean examples through what looks for reuse and through what compares two revisions: a relocation, a
generalization, a substitution that looks right and is not, and a disappearance nothing decides.  For each: what was found
mechanically, what a person had to supply, what Lean's kernel made of it, and what it does to the class and the number.

    python3 CascadeMemory/consolidation/tests/discovery_and_migration_test.py [--show]        (needs the Lean of the tools)
"""
import json
import os
import pathlib
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent), str(HERE.parents[2] / "CascadeServer/gateway")]
import compare as C  # noqa: E402
import finder  # noqa: E402
import reasoning as RE  # noqa: E402
from cascade_gateway import structure as ST, sweep as SW  # noqa: E402

BASE = """
namespace Pan
def Meets {α : Type} (R : α → α → Prop) (x y : α) : Prop := ∃ z, R x z ∧ R y z
theorem meets_of_common {α : Type} {R : α → α → Prop} {x y z : α} (h : R x z) (h' : R y z) : Meets R x y := ⟨z, h, h'⟩
end Pan
"""
SYMM = """theorem {name} {{α : Type}} {{R : α → α → Prop}} {{x y : α}} (h : Meets R x y) : Meets R y x :=
  let ⟨z, a, b⟩ := h; ⟨z, b, a⟩
"""
SPECIAL = """theorem symm_with {α : Type} {R : α → α → Prop} {x y : α} (h : Meets R x y) (p : Prop) (hp : p) : p ∧ Meets R y x ∧ p := by
  have key : Meets R y x := by
    obtain ⟨z, a, b⟩ := h
    exact ⟨z, b, a⟩
  exact ⟨hp, key, hp⟩
theorem symm_nat (x y : Nat) (h : Meets (· ≤ ·) x y) : Meets (· ≤ ·) y x := by
  obtain ⟨z, a, b⟩ := h
  exact ⟨z, b, a⟩
"""
# the premises have the form of `meets_of_common`'s, and share no witness
APART = """theorem apart {α : Type} {R : α → α → Prop} {x y z w : α} (hR : ∀ a b, R x a → R y b → R y a) (h : R x z) (h' : R y w) :
    Meets R x y ∧ True := by
  have key : Meets R x y := ⟨z, h, hR z w h h'⟩
  exact ⟨key, trivial⟩
"""
PICK = "def {name} (n : Nat) : Nat := n * 7 + 3\n"
wrap = lambda *parts: "import Pan.Base\nnamespace Pan\n" + "".join(parts) + "end Pan\n"  # noqa: E731
OLD = wrap(SYMM.format(name="meets_symm"), SPECIAL, APART, PICK.format(name="pick"))
BEFORE = {"Pan/Base.lean": BASE, "Pan/Old.lean": OLD}
AFTER = {
    # the statement moves to another module under another name
    "relocation": {"Pan/Old.lean": wrap(SPECIAL, APART, PICK.format(name="pick")), "Pan/Symm.lean": wrap(SYMM.format(name="swap"))},
    # the special case goes, and the general theorem stands for it
    "generalization": {"Pan/Old.lean": OLD.replace(SPECIAL[SPECIAL.index("theorem symm_nat"):], "")},
    # `apart` goes, on the word of a lead that `meets_of_common` does its work
    "substitution": {"Pan/Old.lean": OLD.replace(APART, "")},
    # `pick` goes, and two definitions have its content
    "disappearance": {"Pan/Old.lean": OLD.replace(PICK.format(name="pick"), PICK.format(name="choose") + PICK.format(name="select"))},
}
# the statement the substitution would need, refuted
COUNTER = """import Pan.Base
theorem no : ¬ ∀ (R : Nat → Nat → Prop) (x y z w : Nat), R x z → R y w → Pan.Meets R x y := fun h => by
  obtain ⟨c, a, b⟩ := h (fun a b => a = b) 0 1 0 1 rfl rfl
  exact absurd (a.trans b.symm) (by decide)
#print axioms no
"""


class Together(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="discovery-migration-")
        cls.root = pathlib.Path(cls.tmp.name)
        cls.lean, paths, cls.foundation, _ = finder.lean_setup()
        cls.paths = paths
        cls.exe, cls.key = finder.build_tool(cls.lean, cls.foundation)
        cls.facts, cls.env, cls.units = {}, {}, {}
        for name, files in {"before": {}, **AFTER}.items():
            cls.read(name, {**BEFORE, **files})
        tool, _ = RE.tool(cls.lean, cls.foundation)
        out = cls.root / "reasoning"
        cls.found = RE.build(out / "out", lambda m: None, (cls.env["before"], cls.units["before"], [], cls.foundation), out)
        cls.leads = json.loads((out / "out/leads.json").read_text())["leads"]
        cls.said = {}

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()
        if "--show" in sys.argv:
            print(json.dumps({"lean": cls.foundation["lean"], "foundation": cls.foundation["build_id"], "tools": C.tool_digests(),
                              "facts": {k: f.facts_digest for k, f in cls.facts.items()}, **cls.said}, indent=1, ensure_ascii=False))

    @classmethod
    def compile(cls, src, out, rel, env):
        olean = out / (rel[:-5] + ".olean")
        olean.parent.mkdir(parents=True, exist_ok=True)
        p = subprocess.run(["lean", f"--root={src}", "-o", str(olean), str(src / rel)], env=env, capture_output=True, text=True)
        assert p.returncode == 0 and ": error" not in p.stdout, p.stdout + p.stderr
        return olean, p.stdout

    @classmethod
    def read(cls, name, files):
        src, out = cls.root / name / "src", cls.root / name / "olean"
        env = cls.env[name] = dict(cls.lean, LEAN_PATH=os.pathsep.join([str(out), *cls.paths]))
        units = cls.units[name] = []
        for rel, text in files.items():
            (src / rel).parent.mkdir(parents=True, exist_ok=True)
            (src / rel).write_text(text.lstrip("\n"), encoding="utf-8")
            olean, _ = cls.compile(src, out, rel, env)
            units.append({"id": "research:" + rel[:-5], "tier": "research", "modpath": rel[:-5], "module": rel[:-5].replace("/", "."),
                          "olean": str(olean), "file": rel, "state": "ok", "key": text})
        finder.read_units(units, env, cls.exe, cls.key, {"lean": cls.foundation["lean"], "foundation": cls.foundation["build_id"]},
                          dump=cls.root / name / "dump", jobs=1, say=lambda m: None)
        cls.facts[name] = C.load_facts(cls.root / name / "dump", {"revision": name})

    def against(self, name, evidence=None):
        res = C.compare(self.facts["before"], self.facts[name], evidence)
        self.assertEqual(res["execution"]["status"], "completed", res["execution"])
        return res, {r["name"]: r for r in res["records"]}

    def recover(self, name, old, statement, new, adapter):
        out = C.recover([{"old": {"name": old, "statement": statement}, "new": new, "adapter": adapter}], self.facts["before"],
                        self.facts[name], imports=[u["module"] for u in self.units[name]], env=self.env[name])
        self.assertEqual(out["execution"]["status"], "completed", out["execution"])
        return out

    def lead(self, *names):
        return [x for x in self.leads if x["kind"] == "proved_inside" and set(names) <= set(x["names"])]

    def test_a_relocation(self):
        res, rec = self.against("relocation")
        f, r = res["finding"], rec["Pan.meets_symm"]
        self.assertEqual((r["class"], r["target"]["name"], r["target"]["module"]), ("M1", "Pan.swap", "Pan.Symm"))
        self.assertEqual((f["classes"]["M2"], f["classes"]["M3"], res["coverage"]["unresolved"]), (0, 0, 0))
        self.assertEqual((f["version"]["status"], f["version"]["level"]), ("proposed", "minor"))
        self.said["relocation"] = {"found": f["proposed_mappings"], "supplied by a person": None, "class": r["class"], "version": f["version"]}

    def test_a_generalization(self):
        # two instruments see it unasked: the sweep, that one statement is an instance of the other; the reading of proofs, that
        # the general theorem is proved again inside another proof, where the kernel accepts it
        rows = [{"corpus": "research", "name": d, "kind": "theorem", "module": "Pan.Old", "stree": t, "written": True, "value_refs": []}
                for d, t in self.trees("before", ["Pan.meets_symm", "Pan.symm_nat"]).items()]
        swept = [c for c in SW.run(rows, {"Pan"}, log=lambda m: None)["candidates"] if c["kind"] == "generalization"]
        self.assertEqual([(c["detail"]["general"], c["detail"]["specific"]) for c in swept], [("Pan.meets_symm", "Pan.symm_nat")])
        (x,) = self.lead("Pan.symm_with", "Pan.meets_symm")
        self.assertEqual(x["trial"]["result"], "kernel", x)
        # neither says that the special theorem may go: without a witness its going is a gap and settles nothing
        res, rec = self.against("generalization")
        bare = rec["Pan.symm_nat"]
        self.assertFalse(res["finding"]["complete"])
        self.assertNotIn(bare.get("class"), ("M0", "M1", "M2"))
        out = self.recover("generalization", "Pan.symm_nat", "∀ (x y : Nat), Pan.Meets (· ≤ ·) x y → Pan.Meets (· ≤ ·) y x", "Pan.meets_symm",
                           "fun _ _ h => Pan.meets_symm h")
        self.assertEqual(out["rejected"], [], out["rejected"])
        (w,) = out["witnesses"]
        res, rec = self.against("generalization", {"kind": "restate", "mapping": {"declarations": {"Pan.symm_nat": "Pan.meets_symm"}}, "witnesses": [w]})
        r = rec["Pan.symm_nat"]
        self.assertEqual((r["class"], w["direction"], w["transformation"], res["coverage"]["unresolved"]), ("M2", "one_way", ["application", "instantiation"], 0))
        self.assertEqual((res["finding"]["version"]["status"], res["finding"]["version"]["level"]), ("proposed", "major"))
        self.said["generalization"] = {"found": {"sweep": swept[0]["detail"], "proofs": x["names"], "kernel trial of the reuse": x["trial"]["result"]},
                                       "without a witness": bare.get("class") or bare["reason"], "supplied by a person": w["source"],
                                       "witness": {k: w[k] for k in ("id", "direction", "transformation", "axioms")}, "class": r["class"],
                                       "version": res["finding"]["version"]}

    def test_a_substitution_that_looks_right(self):
        (x,) = self.lead("Pan.apart", "Pan.meets_of_common")
        self.assertEqual(x["trial"]["result"], "refused", x)
        out = self.recover("substitution", "Pan.apart",
                           "∀ {α : Type} {R : α → α → Prop} {x y z w : α}, (∀ a b, R x a → R y b → R y a) → R x z → R y w → Pan.Meets R x y ∧ True",
                           "Pan.meets_of_common", "fun _ h h' => ⟨Pan.meets_of_common h h', trivial⟩")
        self.assertEqual((out["witnesses"], len(out["rejected"])), ([], 1))
        # the refusal proves no inequivalence; a counterexample to what was proposed does its own work
        src = self.root / "before/src"
        (src / "No.lean").write_text(COUNTER, encoding="utf-8")
        _, printed = self.compile(src, self.root / "before/olean", "No.lean", self.env["before"])
        self.assertNotIn("sorryAx", printed)
        res, rec = self.against("substitution", {"kind": "restate", "mapping": {"declarations": {"Pan.apart": "Pan.meets_of_common"}}})
        r = rec["Pan.apart"]
        self.assertNotIn(r.get("class"), ("M0", "M1", "M2"), r)
        self.assertEqual(res["finding"]["version"]["level"], "major")
        self.said["substitution"] = {"found": x["names"], "kernel trial of the reuse": x["trial"], "recovery refused": out["rejected"][0]["why"][:2],
                                     "counterexample": printed.strip(), "class": r.get("class") or r["reason"], "version": res["finding"]["version"]}

    def test_a_disappearance_nothing_decides(self):
        res, rec = self.against("disappearance")
        r, v = rec["Pan.pick"], res["finding"]["version"]
        self.assertEqual((r["status"], v["status"]), ("unresolved", "lower_bound"), r)
        self.assertTrue(v["no_number_because"])
        # a person's word settles which it is, and only then is it checked and counted
        told, rec = self.against("disappearance", {"kind": "rename", "mapping": {"declarations": {"Pan.pick": "Pan.select"}}})
        self.assertEqual((rec["Pan.pick"]["class"], told["finding"]["version"]["status"], told["finding"]["version"]["level"]), ("M1", "proposed", "minor"))
        # and a false word is not believed
        false, rec = self.against("disappearance", {"kind": "rename", "mapping": {"declarations": {"Pan.pick": "Pan.meets_symm"}}})
        self.assertNotIn(rec["Pan.pick"].get("class"), ("M0", "M1", "M2"))
        self.said["disappearance"] = {"outstanding": r["reason"], "version": v, "once a person says which": told["finding"]["version"],
                                      "told wrongly": rec["Pan.pick"].get("class") or rec["Pan.pick"]["reason"]}

    def trees(self, name, wanted):
        """The statements as the served structure holds them (DeclTrace, the reader the population is made with)."""
        d = self.root / name
        body = (HERE.parents[2] / "CascadeLab/cascadelab/directory/DeclTrace.body.lean").read_text(encoding="utf-8")
        (d / "Probe.lean").write_text("import Pan.Old\nimport Lean\n" + body, encoding="utf-8")
        env = dict(self.env[name], CASCADELAB_ROOTS="Pan.Old", CASCADELAB_OUT=str(d / "trace.jsonl"), CASCADELAB_STREE="1")
        p = subprocess.run(["lean", str(d / "Probe.lean")], env=env, capture_output=True, text=True, cwd=d)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        rows = {r["name"]: r for r in map(json.loads, (d / "trace.jsonl").read_text().splitlines()) if "name" in r}
        return {n: rows[n]["stree"] for n in wanted}


if __name__ == "__main__":
    unittest.main(argv=[a for a in sys.argv if a != "--show"])
