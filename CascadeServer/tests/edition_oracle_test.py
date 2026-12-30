"""CE-595 independent four-unit oracle. No refresh, extractor or index builder.

Theorem statements and proof uses hand-enumerated before opening the readers.
Only the four Garden units count. Outside constants (True, And, trivial) do not.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import core, edition, facts, population, receipts


A, B, C, D = NAMES = ("Garden.origin", "Garden.West.stop", "Garden.East.stop", "Garden.link")
# A := trivial, B := A, C := ⟨A, A⟩, D := And.left (And.intro B C).
# Five occurrences, four distinct ordered pairs. The graph counts units.
USED = {A: [], B: [A], C: [A], D: [B, C]}
USERS = {A: [B, C], B: [D], C: [D], D: []}
REACHED = {A: [], B: [A], C: [A], D: [B, C, A]}
DOWNSTREAM = {A: [B, C, D], B: [D], C: [D], D: []}
ONE, TWO = "1" * 40, "2" * 40


def digest(raw):
    if not isinstance(raw, bytes):
        raw = json.dumps(raw, sort_keys=True).encode()
    return hashlib.sha256(raw).hexdigest()


def write(path, data):
    raw = data if isinstance(data, bytes) else json.dumps(data, sort_keys=True).encode()
    path.write_bytes(raw)
    return digest(raw)


def lines(rows):
    return b"".join(json.dumps(r).encode() + b"\n" for r in rows)


def fixture(root, rev):
    """Handwrite the publication wire format, including a separate aggregate."""
    f, g, p = (root / n for n in ("facts", "graph", "population"))
    for folder in (f, g, p):
        folder.mkdir(parents=True)
    # Second edition moves B to West.lean and replaces C's proof, keeping C's statement.
    rows = []
    for name, module, statement, proof, refs in [
        (A, "Grove", "True", "trivial", []),
        (B, "Paths" if rev == ONE else "West", "True", A, [A]),
        (C, "Paths", "True ∧ True", f"⟨{A}, {A}⟩" if rev == ONE else f"And.intro {A} {A}", [A, A]),
        (D, "Join", "True", f"And.left (And.intro {B} {C})", [B, C]),
    ]:
        rows.append(dict(name=name, module=module, file=module+".lean", kind="theorem", tier="research",
                         sig=f"{name} : {statement}", binders=[], type=statement, stree=[],
                         refs={"statement": [], "proof": refs},
                         digests={"statement": digest(statement), "body": digest(proof)}))
    files = {"facts.jsonl": write(f / "facts.jsonl", lines(rows)), "wanted.json": write(f / "wanted.json", {}),
             "headers.json": write(f / "headers.json", {})}
    manifest = write(f / "FACTS.json", {"schema": "CASCADE-FACTS-1", "files": files})
    f_output = digest([*files.items(), ("FACTS.json", manifest)])
    bits = dict(statement=1, definition=2, proof=4, generated_statement=8, generated_definition=16, generated_proof=32)
    blobs = {
        "manifest.json": {"view": "garden", "bits": bits, "complete": True, "layers": {"exact": True},
                          "inputs": {"facts.jsonl": files["facts.jsonl"]}},
        "names.json": {"view": "garden", "names": NAMES},
        # Distinct proof targets, delta-coded in declaration order. Literal, independent of expected tables.
        "uses.json": {"view": "garden", "uses": [[], [0, 4], [0, 4], [1, 4, 1, 4]]},
    }
    g_files = {n: write(g / n, data) for n, data in blobs.items()}
    g_files["files.json"] = write(g / "files.json", {"files": {n: [(g/n).stat().st_size, h] for n, h in g_files.items()}})
    g_output = digest([["graph", digest(sorted(g_files.items()))]])
    structure = write(p / "structure.jsonl", lines(rows))
    meta = {"schema": "CASCADE-POPULATION-1", "revision": rev, "build": {"checkout": rev},
            "foundation": "garden", "structure": {"file": "structure.jsonl", "sha256": structure, "records": 4}}
    p_output = digest([["structure.jsonl", structure], ["POPULATION.json", digest(meta)]])
    write(p / "POPULATION.json", dict(meta, foundation="garden-build"))
    outputs = {"facts": f_output, "graph": g_output, "population": p_output}
    stages = {k: {"output": v} for k, v in outputs.items()}
    stages["graph"]["inputs"] = {"facts": f_output}
    write(root / "EDITION.json", {"schema": "CASCADE-CORPUS-EDITION-1", "revision": rev,
          "foundation": "garden", "foundation_build": "garden-build", "stages": stages,
          "outputs": digest(outputs), "coverage": {"left_out": 0}})
    return outputs


class Oracle(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.one, self.two = self.root / "first", self.root / "second"
        self.outputs = fixture(self.one, ONE)
        fixture(self.two, TWO)
        self.enterContext(patch.dict(os.environ, CASCADE_CORPUS_DIR=str(self.root)))
        self.addCleanup(edition.SNAP.reset, edition.SNAP.set(None))
        self.addCleanup(edition.PIN.reset, edition.PIN.set(None))
        self.publish(self.one)
        edition.bind()

    def publish(self, home):
        (self.root / "new").symlink_to(home)
        (self.root / "new").replace(self.root / "current")
        write(self.root / "wanted.json", {"key": home.name})

    def test_oracle(self):
        f = facts.served()
        self.assertEqual(f.complete, (True, []))
        self.assertCountEqual(f.rows, NAMES)
        self.assertCountEqual(f.like("stop"), [B, C])
        self.assertEqual(f.get(C)["refs"]["proof"], [A, A])
        for direction, transitive, table in (("uses", False, USED), ("used_by", False, USERS),
                                             ("uses", True, REACHED), ("used_by", True, DOWNSTREAM)):
            for name in NAMES:
                rows = f.trace(name, direction, transitive)
                self.assertCountEqual([r["name"] for r in rows], table[name])
                self.assertTrue(all(r["in"] == ["proof"] for r in rows))
        pop, label = population.state(self.one / "population", "garden-build", edition.stamp())
        self.assertEqual(label["revision"], ONE)
        self.assertCountEqual(pop.rows(), NAMES)
        self.assertCountEqual([name for _, name in pop.named("stop", 10)], [B, C])

    def test_survivors_and_relocation(self):
        def evidence(name):
            f = facts.served()
            return {"declaration": receipts.declaration(f.get(name), f.users(name), f.complete[0])}

        west, east = evidence(B), evidence(C)
        diff = receipts.compared(west, east, {B: C})
        self.assertEqual(diff["change"], "changed")
        self.assertCountEqual(diff["survivors"], [{"keep": B, "users_to_check": [D]},
                                                 {"keep": C, "users_to_check": [D]}])
        self.publish(self.two)
        self.assertEqual(evidence(B), west)
        self.assertTrue(edition.stamp()["retained"])
        edition.bind()
        self.assertEqual(receipts.compared(west, evidence(B))["change"], "relocation")
        self.assertEqual(receipts.compared(east, evidence(C))["change"], "same statement")

    def test_swapped_row_with_matching_local_manifest(self):
        self.assertEqual(facts.served().get(B)["name"], B)
        f = self.one / "facts"
        rows = [json.loads(line) for line in (f / "facts.jsonl").read_bytes().splitlines()]
        rows[1] = dict(rows[2], name=B)
        meta = json.loads((f / "FACTS.json").read_bytes())
        meta["files"]["facts.jsonl"] = write(f / "facts.jsonl", lines(rows))
        write(f / "FACTS.json", meta)
        with self.assertRaises(core.GatewayError):
            facts.served()

    def test_mixed_population(self):
        shutil.copytree(self.two / "population", self.one / "population", dirs_exist_ok=True)
        with self.assertRaises(core.GatewayError):
            population.state(self.one / "population", "garden-build", edition.stamp())

    def test_revision_only_swap_on_cold_read(self):
        path = self.one / "population" / "POPULATION.json"
        write(path, dict(json.loads(path.read_bytes()), revision=TWO))
        with self.assertRaises(core.GatewayError):
            population.state(path.parent, "garden-build", edition.stamp())

    def test_mixed_population_directory(self):
        # An independently valid population cannot inherit the stamp of another edition.
        with patch.dict(os.environ, CASCADE_POPULATION_DIR=str(self.two / "population")):
            with self.assertRaises(core.GatewayError):
                path = population.default_dir(edition.served()[0])
                population.state(path, "garden-build", edition.stamp())

    def test_foreign_receipt(self):
        old = edition.stamp()
        self.publish(self.two)
        edition.bind()
        with self.assertRaises(core.GatewayError):
            receipts.read({}, "trace_dependencies", stamp=old, stage="graph")

    def test_mixed_graph(self):
        shutil.copytree(self.two / "graph", self.one / "graph", dirs_exist_ok=True)
        f = facts.served()
        self.assertIsNone(f.references)
        self.assertFalse(f.complete[0])
        self.assertNotIn("users", receipts.declaration(f.get(A), f.users(A), f.complete[0]))


if __name__ == "__main__":
    unittest.main()
