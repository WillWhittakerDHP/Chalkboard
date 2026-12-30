"""Synthetic populations, forced publications and the evidence returned by actual gateway readers."""
import asyncio
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "CascadeServer/gateway"))
sys.path.insert(0, str(ROOT / "CascadeMemory/consolidation"))
import refresh
from cascade_gateway import app as A, core as C, edition as ED, facts as F, population as PO, receipts as RC


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False))


def publish(d, user, *, graph=True, duplicate=False):
    """Use the writer's normal hashes, including its changes to published population metadata."""
    for name in ("facts", "population", "views"):
        (d / name).mkdir(parents=True, exist_ok=True)
    rows = [{"name": n, "module": "M", "tier": "research", "kind": "theorem", "refs": {"proof": []},
             "digests": {"statement": "P → Q"}} for n in ("M.head", user)]
    if duplicate:
        rows.append(dict(rows[0], module="Other"))
    facts = d / "facts"
    (facts / "facts.jsonl").write_text("".join(json.dumps(r) + "\n" for r in rows))
    for n in ("headers.json", "wanted.json"):
        write(facts / n, {})
    hashes = {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in facts.glob("*") if p.name != "FACTS.json"}
    write(facts / "FACTS.json", {"schema": F.SCHEMA, "files": hashes})
    (d / "views/landscape.md").write_text(user)
    pop = d / "population"
    write(pop / "structure.jsonl", {"name": user, "kind": "theorem", "tier": "research", "stree": "P"})
    meta = {"schema": PO.SCHEMA, "foundation": "portable", "revision": None, "build": {"checkout": None},
            "structure": {"file": "structure.jsonl", "sha256": hashlib.sha256((pop / "structure.jsonl").read_bytes()).hexdigest()}}
    write(pop / "POPULATION.json", meta)
    paths = {"facts": [facts / n for n in refresh.FACTS], "views": [d / "views"],
             "population": [pop / "structure.jsonl", pop / "POPULATION.json"]}
    if graph:
        g = d / "graph"
        g.mkdir(exist_ok=True)
        write(g / "names.json", {"view": "v", "names": ["M.head", user]})
        write(g / "uses.json", {"view": "v", "uses": [[], [0, 4]]})
        write(g / "manifest.json", {"view": "v", "bits": F.BITS, "complete": True,
                                    "layers": {"exact": True}, "inputs": hashes})
        write(g / "files.json", {"files": {p.name: [0, hashlib.sha256(p.read_bytes()).hexdigest()] for p in g.glob("*.json")
                                          if p.name != "files.json"}})
        paths["graph"] = [g]
    outputs = {n: refresh.output_digest(n, p) for n, p in paths.items()}
    stages = {n: {"output": h} for n, h in outputs.items()}
    stages["views"]["inputs"] = {"facts": outputs["facts"]}
    write(pop / "POPULATION.json", dict(meta, foundation="installed", revision=user))
    write(d / "EDITION.json", {"schema": ED.SCHEMA, "foundation": "portable", "foundation_build": "installed",
                               "revision": user, "outputs": refresh.tree.digest_obj(outputs), "stages": stages})


class Reads(unittest.TestCase):
    def setUp(self):
        self.store = tempfile.TemporaryDirectory()
        self.addCleanup(self.store.cleanup)
        self.root = Path(self.store.name)
        self.a, self.b = (self.root / "editions" / k for k in ("corpus--a", "corpus--b"))
        self.enterContext(patch.dict(os.environ, CASCADE_CORPUS_DIR=str(self.root)))
        self.addCleanup(ED.SNAP.set, None)
        self.addCleanup(F._CACHE.clear)
        self.addCleanup(PO._CACHE.clear)
        self.addCleanup(ED._members.cache_clear)

    def serve(self, d):
        (self.root / "next").symlink_to(d)
        os.replace(self.root / "next", self.root / "current")
        write(self.root / "wanted.json", {"key": d.name})

    def test_retained(self):
        for graph in (True, False):
            for d in (self.a, self.b):
                if d.exists():
                    shutil.rmtree(d)
                publish(d, "M." + d.name[-1], graph=graph)
            for x, y in ((self.a, self.b), (self.b, self.a)):
                for warm in (False, True):
                    self.serve(x)
                    ED.bind()
                    if warm:
                        F.served()
                    name = "M." + x.name[-1]
                    self.assertIn(name, F.served().rows)
                    trace = A._corpus_trace("M.head", "used_by", 3, False)(False)
                    if graph:
                        self.assertEqual([(r["name"], r["in"]) for r in trace["used_by"]], [(name, ["proof"])])
                    else:
                        self.assertFalse(trace["complete"])
                        self.assertNotIn("count", trace)
                    self.serve(y)
                    self.assertEqual(ED.artifact(x / "views", "landscape.md").decode(), name)
                    self.assertTrue(ED.stamp()["retained"])
                    self.assertFalse(ED.stamp()["current"])
                    self.assertIn(name, F.served().rows)
                    ED.SNAP.set(None)
                    self.assertEqual(ED.key(), y.name)
                    self.assertIn("M." + y.name[-1], F.served().rows)

    def test_swapped(self):
        publish(self.a, "M.a")
        publish(self.b, "M.b")
        self.serve(self.a)
        ED.bind()
        F.served()
        self.assertEqual(PO.load(self.a / "population")[0].meta["revision"], "M.a")
        for name in ("facts", "population", "views"):
            shutil.copytree(self.b / name, self.a / name, dirs_exist_ok=True)
        for reader in (F.served, lambda: PO.load(self.a / "population"), lambda: ED.artifact(self.a / "views", "landscape.md")):
            with self.assertRaises(C.GatewayError):
                reader()
        # A valid new record and directory under the old key cannot change an in-progress request either.
        shutil.copytree(self.b, self.a, dirs_exist_ok=True)
        with self.assertRaises(C.GatewayError):
            F.served()
        ED.SNAP.set(None)
        self.assertIn("M.b", F.served().rows)
        self.assertNotIn("M.a", F.served().rows)

    def test_pinned_alias(self):
        publish(self.a, "M.a")
        self.serve(self.a)
        write(self.root / "pinned.json", {"pin": {"edition": self.a.name, "state": "ok"}})
        self.addCleanup(ED.PIN.reset, ED.PIN.set("pin"))
        ED.bind()
        stamp = ED.stamp()
        self.assertEqual((stamp["revision"], stamp["built_revision"]), ("pin", "M.a"))
        pop, label = PO.state(self.a / "population", "installed", stamp)
        self.assertEqual((pop.meta["revision"], label["served_revision"]), ("M.a", "pin"))
        receipt = RC.read({}, "search_theorems", stamp=stamp, stage="population", population=label)["receipt"]
        self.assertEqual((receipt["revision"], receipt["built_revision"]), ("pin", "M.a"))

    def test_interrupted(self):
        publish(self.a, "M.a")
        self.serve(self.a)
        write(self.root / "wanted.json", {"key": self.b.name})
        write(self.root / "refresh.json", {"state": "failed", "error": "interrupted"})
        self.assertIn("interrupted", ED.stamp()["why"])
        self.assertIn("M.a", F.served().rows)
        self.b.mkdir()
        self.serve(self.b)
        self.assertIsNone(ED.key())
        with self.assertRaises(C.GatewayError):
            F.served()

    def test_label_cache_and_ambiguous(self):
        publish(self.a, "M.a", duplicate=True)
        self.serve(self.a)
        f = F.served()
        self.assertIn("M.a", f.rows)
        with self.assertRaisesRegex(C.GatewayError, "ambiguous"):
            f.get("M.head")
        p = self.a / "EDITION.json"
        before = p.stat().st_mtime_ns
        self.assertEqual(ED.stamp()["revision"], "M.a")
        write(p, dict(ED._read(p), revision="M.b"))
        os.utime(p, ns=(before, before))
        self.assertEqual(ED.stamp()["revision"], "M.b")

    def test_missing_graph_uses_the_permitted_probe(self):
        publish(self.a, "M.a", graph=False)
        self.serve(self.a)
        ED.bind()
        probe = {"answered_from": "probe", "complete": True, "uses": [{"name": "M.probe"}]}
        token = A.PRINCIPAL.set(C.Principal("test", "test", ["inspect"]))
        self.addCleanup(A.PRINCIPAL.reset, token)
        with patch.object(A.I, "trace_dependencies", return_value=probe):
            got = asyncio.run(A.trace_dependencies("M.head", method="probe"))
            self.assertTrue(got["complete"])
            self.assertEqual(got["uses"], [{"name": "M.probe"}])
            self.assertNotIn("edition", got["receipt"])

    def test_binders_and_survivors(self):
        def declaration(n, args, user):
            sig = n + " : " + " → ".join([*args, "Q"])
            row = {"name": n, "module": n[0], "sig": sig, "digests": {"statement": sig.partition(": ")[2]},
                   "binders": [["d", 1] for _ in args]}
            return {"declaration": RC.declaration(row, {"proof": [user]}, True)}
        x, y = declaration("A.foo", ["P"], "A.use"), declaration("B.foo", ["P"], "B.use")
        link = {"A.foo": "B.foo"}
        self.assertEqual(RC.compared(x, y)["change"], "missing map")
        moved = RC.compared(x, y, link)
        self.assertEqual(moved["change"], "relocation")
        self.assertEqual(moved["survivors"], [{"keep": "A.foo", "users_to_check": ["B.use"]},
                                               {"keep": "B.foo", "users_to_check": ["A.use"]}])
        z = declaration("B.foo", ["P", "R"], "B.use")
        self.assertEqual(RC.compared(x, z, link)["added"], ["R"])
        del z["declaration"]["binders"]
        self.assertEqual(RC.compared(x, z, link)["change"], "unknown")
        # A new, even unused mention changes observed users. It cannot establish necessity.
        z["declaration"]["users"].append("B.refused")
        self.assertIn("neither necessity", RC.compared(x, z, link)["note"])

    def test_same_instrument_resident_and_workspace(self):
        publish(self.a, "M.a")
        directory = self.a / "index"
        shutil.copytree(ROOT / A.CO.DIR, directory)
        expected = refresh.output_digest("index", [directory])
        meta = ED._read(directory / "META.json")
        meta["source"]["foundation_build"] = "installed"
        write(directory / "META.json", meta)
        record = ED._read(self.a / "EDITION.json")
        record["stages"]["index"] = {"output": expected}
        record["outputs"] = refresh.tree.digest_obj({k: v["output"] for k, v in record["stages"].items()})
        write(self.a / "EDITION.json", record)
        self.serve(self.a)
        ED.bind()
        with patch.object(C, "REPO_SNAPSHOT", ROOT):
            resident = asyncio.run(A.CO.ask("coverage", []))
        script = A.CO.SCRIPT
        repo = self.root / "w/repo"
        target = repo / script
        shutil.copytree((ROOT / script).parent, target.parent,
                        ignore=shutil.ignore_patterns("index", "tests", "__pycache__"))
        target.write_text(target.read_text() + "\n# workspace variant\n")
        args = [script, "--index", str(directory), "coverage"]
        with patch.object(C, "WS_ROOT", self.root):
            src = RC.job("w", {"build_id": "installed"}, "python", args, ED.served())
            proc = subprocess.run([sys.executable, "-I", "-B", *args], cwd=repo, capture_output=True, text=True)
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(resident["counts"], json.loads(proc.stdout)["counts"])
            branch = RC.finished(src, "w", proc.returncode)
        self.assertEqual(resident["receipt"]["index"], expected)
        diffs = RC.compared(resident["receipt"], branch)
        self.assertTrue({"origin", "executable", "inputs"} <= {r["field"] for r in diffs["differ"]})
        self.assertFalse(diffs["comparable"])

    def test_workspace_evidence(self):
        publish(self.a, "M.a")
        self.serve(self.a)
        ED.bind()
        script = "CascadeMemory/consolidation/existing.py"
        w = self.root / "w/repo" / script
        w.parent.mkdir(parents=True)
        w.write_text("print('branch')")
        with patch.object(C, "WS_ROOT", self.root):
            src = RC.job("w", {"build_id": "B"}, "python", [script, "coverage"], ED.served())
            w.write_text("print('other')")
            branch = RC.finished(src, "w", 0)
        self.assertTrue(branch["mixed"] and branch["partial"])
        with patch.object(C, "REPO_SNAPSHOT", ROOT):
            resident = RC.read({}, "existing", stamp=ED.stamp(), stage="facts", script=script)["receipt"]
        self.assertNotEqual(resident["executable"], branch["executable"])
        diff = RC.compared(resident, branch)
        self.assertFalse(diff["comparable"])
        self.assertIn("origin", [row["field"] for row in diff["differ"]])
        cut = RC.output({"receipt": dict(branch, partial=False)}, "abc", "", 2, 2)["receipt"]
        self.assertIn("job output truncated", cut["losses"])
        self.assertTrue(cut["partial"])


if __name__ == "__main__":
    unittest.main()
