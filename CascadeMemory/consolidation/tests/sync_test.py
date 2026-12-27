#!/usr/bin/env python3
"""Synchronizing a workspace (sync.py) on a small repository, with Lean and Git: a workspace pinned before a
rename, a merge of duplicates and a reuse of a name gets the right plan, nothing changes until it is applied, and the
reused reference is reported, never rewritten.  Skips where there is no Lean.  With a second toolchain and a foundation
compiled by it, the same sources are read on both, and nothing is synchronized from one to the other.

    [SECOND_LEAN_BIN=DIR SECOND_FOUNDATION=DIR] python3 CascadeMemory/consolidation/tests/sync_test.py
"""
import json
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent.parent
LEAN = bool(shutil.which("lean")) and os.environ.get("CASCADE_CONSOLIDATION_PORTABLE") == "1" \
    and bool(os.environ.get("CASCADE_FOUNDATION"))
SECOND = os.environ.get("SECOND_LEAN_BIN"), os.environ.get("SECOND_FOUNDATION")
PIN = """namespace Cascade.Pan
def lid (n : Nat) : Nat := n + 1
def cover (n : Nat) : Nat := n + 2
def cover' (n : Nat) : Nat := n + 2
def rim (n : Nat) : Nat := n * 2
theorem lid_pos (n : Nat) : 0 < lid n := Nat.succ_pos n
end Cascade.Pan
"""
# main: `lid` is renamed, `cover'` is merged into `cover`, and `rim` is given away and used for something else
MAIN = """namespace Cascade.Pan
def closure (n : Nat) : Nat := n + 1
def cover (n : Nat) : Nat := n + 2
def edge (n : Nat) : Nat := n * 2
def rim (n : Nat) : Nat := n * 3
theorem closure_pos (n : Nat) : 0 < closure n := Nat.succ_pos n
end Cascade.Pan
"""
OWN = """import CascadeMemory.Pan.Basic
open Cascade.Pan
namespace Cascade.Stove
def boils (n : Nat) : Nat := lid n + Cascade.Pan.cover' n
theorem boils_pos (n : Nat) : 0 < lid n := lid_pos n
end Cascade.Stove
"""
RIM = """import CascadeMemory.Pan.Basic
namespace Cascade.Stove
def around (n : Nat) : Nat := Cascade.Pan.rim n
end Cascade.Stove
"""
READ = """import pathlib, sys
sys.path.insert(0, sys.argv[1])
import compare, relocate, tree
state = relocate.TreeState(dump=tree.DATA / "whole")
relocate.build_and_dump(state)
out = pathlib.Path(sys.argv[2]); out.mkdir(parents=True)
compare.pack(tree.DATA / "whole", out / "reading.json.gz", {"revision": sys.argv[3]})
"""


@unittest.skipUnless(LEAN, "no Lean here")
class Sync(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory(prefix="sync-test-")
        t = cls.t = pathlib.Path(cls.tmp.name).resolve()
        cls.repo, cls.readings = t / "repo", t / "readings"
        cls.tools = cls.repo / "CascadeMemory/consolidation"
        shutil.copytree(HERE, cls.tools, ignore=shutil.ignore_patterns("tests", "__pycache__", "*.md"))
        (cls.repo / ".gitignore").write_text(".work\n__pycache__\n")
        shutil.copyfile(HERE.parents[1] / "VERSIONS.json", cls.repo / "VERSIONS.json")
        body = "CascadeLab/cascadelab/directory/DeclTrace.body.lean"
        (cls.repo / body).parent.mkdir(parents=True)
        shutil.copyfile(HERE.parents[1] / body, cls.repo / body)
        (t / "read.py").write_text(READ)
        cls.env = {**os.environ, "GIT_CONFIG_GLOBAL": "/dev/null"}
        for k in ("CASCADE_CONSOLIDATION_DATA",):
            cls.env.pop(k, None)
        cls.git("init", "-q", "-b", "main")
        cls.write("CascadeMemory/Pan/Basic.lean", PIN)
        cls.pin = cls.commit("pin")
        cls.read(cls.pin)
        cls.write("CascadeMemory/Pan/Basic.lean", MAIN)
        cls.main = cls.commit("main")
        cls.read(cls.main)
        cls.git("checkout", "-q", "-b", "lab/x", cls.pin)

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    @classmethod
    def git(cls, *a):
        return subprocess.run(["git", "-C", str(cls.repo), "-c", "user.name=t", "-c", "user.email=t@example.invalid", *a],
                              check=True, capture_output=True, text=True, env=cls.env).stdout.strip()

    @classmethod
    def write(cls, rel, text):
        (cls.repo / rel).parent.mkdir(parents=True, exist_ok=True)
        (cls.repo / rel).write_text(text, encoding="utf-8")

    @classmethod
    def commit(cls, msg):
        cls.git("add", "-A")
        cls.git("commit", "-qm", msg)
        return cls.git("rev-parse", "HEAD")

    @classmethod
    def read(cls, rev, name=None, env=None):
        p = subprocess.run([sys.executable, "-B", str(cls.t / "read.py"), str(cls.tools), str(cls.readings / (name or rev)), rev],
                           cwd=cls.repo, env=env or cls.env, capture_output=True, text=True)
        assert p.returncode == 0, p.stdout[-2000:] + p.stderr[-2000:]

    def sync(self, *args, **env):
        p = subprocess.run([sys.executable, "-I", "-B", str(self.tools / "sync.py"), *map(str, args)], cwd=self.repo, env={**self.env, **env},
                           capture_output=True, text=True)
        line = next((x for x in p.stdout.splitlines() if x.startswith("SYNC-RESULT ")), None)
        self.assertTrue(line, p.stdout[-2000:] + p.stderr[-2000:])
        return p.returncode, json.loads(line[12:])

    def test_plan_then_apply(self):
        files = ["CascadeMemory/Stove/Own.lean", "CascadeMemory/Stove/Rim.lean"]
        self.write(files[0], OWN)
        self.write(files[1], RIM)
        self.commit("own work")
        pin, target = self.readings / self.pin, self.readings / self.main
        code, plan = self.sync("plan", "--pin", pin, "--target", target, "--files", *files)
        self.assertEqual(code, 0, plan)
        self.assertEqual({k: v["to"] for k, v in plan["rewrites"].items()},
                         {"Cascade.Pan.lid": "Cascade.Pan.closure", "Cascade.Pan.lid_pos": "Cascade.Pan.closure_pos",
                          "Cascade.Pan.cover'": "Cascade.Pan.cover"}, plan)
        self.assertEqual([(c["in"], c["reference"]) for c in plan["cannot_rewrite"]], [("Cascade.Stove.around", "Cascade.Pan.rim")], plan)
        self.assertIn("changed or removed in main", plan["cannot_rewrite"][0]["why"])
        self.assertEqual(self.git("status", "--porcelain"), "", "a plan changes nothing")
        # searching the workspace by name reads these files alone (gateway named.py)
        self.write("CascadeMemory/Stove/Bad.lean", "theorem no : False := by decide\n")
        code, seen = self.sync("trace", "--files", *files, "CascadeMemory/Stove/Bad.lean")
        rows = {r["name"]: r for r in map(json.loads, (self.repo / seen["rows"]).read_text().splitlines())}
        self.assertEqual({n for n in rows if "." in n and not n.endswith(("eq_1", "eq_def"))},
                         {"Cascade.Stove.boils", "Cascade.Stove.boils_pos", "Cascade.Stove.around"})
        self.assertIn("Cascade.Pan.lid", json.dumps(rows["Cascade.Stove.boils_pos"]["stree"]))
        self.assertEqual([(r["file"], r["state"]) for r in seen["left_out"]], [("CascadeMemory/Stove/Bad.lean", "failed")])
        (self.repo / "CascadeMemory/Stove/Bad.lean").unlink()
        # what the gateway does: merge, apply, and put it back when that fails
        self.git("merge", "-q", "--no-edit", self.main)
        # but not on anything the plan was not made from, and then nothing is written
        def refused(why, *a, **env):
            code, done = self.sync("apply", "--plan", plan["id"], *a, **env)
            self.assertEqual((code, why in done["stopped"], self.git("status", "--porcelain")), (1, True, ""), done)
        refused("the reading of the target", "--pin", pin, "--target", pin)
        refused("a build it does not record", "--pin", pin, "--target", target, CASCADE_BUILD_ID="1.0.1+lean4.36.0-aaaaaaaaaaaaaaaa")
        for d in (pin, target):
            (d / "READING.json").write_text(json.dumps({"foundation_build": "another"}))
        refused("the reading is of another", "--pin", pin, "--target", target, CASCADE_BUILD_ID="1.0.1+lean4.36.0-aaaaaaaaaaaaaaaa")
        code, seen = self.sync("assess", "--pin", pin, "--files", files[0], CASCADE_BUILD_ID="1.0.1+lean4.36.0-aaaaaaaaaaaaaaaa")
        self.assertEqual((code, "the reading is of another" in seen["stopped"]), (1, True), seen)
        with open(self.tools / "settings.json", "a") as f:
            f.write(" ")
        self.git("add", "-A"); self.git("commit", "-qm", "another tool")
        refused("the tools", "--pin", pin, "--target", target)
        self.git("reset", "-q", "--hard", "HEAD^")
        code, done = self.sync("apply", "--plan", plan["id"], "--pin", pin, "--target", target)
        self.assertEqual(code, 0, done)
        text = (self.repo / files[0]).read_text()
        self.assertIn("Cascade.Pan.closure n + Cascade.Pan.cover n", text)
        self.assertIn("0 < Cascade.Pan.closure n := Cascade.Pan.closure_pos n", text)
        self.assertEqual((self.repo / files[1]).read_text(), RIM, "the reused reference is left as it was")
        self.assertEqual(done["left_for_you"][0]["reference"], "Cascade.Pan.rim")
        self.assertGreaterEqual(done["verified"], 2, done)
        self.git("checkout", "-q", "--", ".")
        code, seen = self.sync("assess", "--pin", target, "--files", files[0])
        self.assertEqual((code, seen["verdict"], [q["kind"] for q in seen["questions"]]), (0, "may be integrated", []), seen)
        # what a plan does not account for is refused: here the workspace's own definition says something else afterwards
        self.write(files[0], OWN.replace("cover' n", "cover' n + 1"))
        code, done = self.sync("apply", "--plan", plan["id"], "--pin", pin, "--target", target)
        self.assertEqual((code, "Cascade.Stove.boils" in done["stopped"]), (1, True), done)
        self.git("checkout", "-q", "--", ".")
        code, done = self.sync("apply", "--plan", "0" * 16, "--pin", pin, "--target", target)
        self.assertEqual((code, "no plan" in done["stopped"]), (1, True), done)

    @unittest.skipUnless(all(SECOND), "no second toolchain here: SECOND_LEAN_BIN and SECOND_FOUNDATION")
    def test_two_toolchains(self):
        """One text read on two builds is two readings: no plan, no assessment and no application crosses them."""
        self.git("checkout", "-q", "-f", "-B", "lab/y", self.pin)
        two = {"PATH": SECOND[0] + os.pathsep + os.environ["PATH"], "CASCADE_FOUNDATION": SECOND[1], "CASCADE_CONSOLIDATION_DATA": str(self.t / "two")}
        self.read(self.pin, "pin-two", {**self.env, **two})
        mine = "CascadeMemory/Stove/Mine.lean"
        self.write(mine, OWN)
        self.commit("own work")
        head = self.git("rev-parse", "HEAD")
        one, other = self.readings / self.pin, self.readings / "pin-two"
        for a, b, env in ((one, other, {}), (other, one, {}), (one, one, two), (other, other, {})):
            code, done = self.sync("plan", "--pin", a, "--target", b, "--files", mine, **env)
            self.assertEqual((code, "another foundation build" in done.get("stopped", "")), (1, True), done)
        for a, env in ((other, {}), (one, two)):
            code, done = self.sync("assess", "--pin", a, "--files", mine, **env)
            self.assertEqual((code, "another foundation build" in done.get("stopped", "")), (1, True), done)
        self.assertEqual((self.git("rev-parse", "HEAD"), self.git("status", "--porcelain")), (head, ""))
        # on its own build each is as before
        for a, env in ((one, {}), (other, two)):
            code, done = self.sync("assess", "--pin", a, "--files", mine, **env)
            self.assertEqual((code, done.get("verdict")), (0, "may be integrated"), done)
        # so the work is carried: published, and opened in a fresh workspace on the other build
        fresh = self.t / "fresh"
        self.git("clone", "-q", "-b", "lab/y", str(self.repo), str(fresh))
        rows = {}
        for where, env in ((self.repo, {}), (fresh, two)):
            p = subprocess.run([sys.executable, "-I", "-B", str(where / self.tools.relative_to(self.repo) / "sync.py"), "trace", "--files", mine],
                               cwd=where, env={**self.env, **env, **({"CASCADE_CONSOLIDATION_DATA": str(fresh / ".work/two")} if env else {})},
                               capture_output=True, text=True)
            line = next((x for x in p.stdout.splitlines() if x.startswith("SYNC-RESULT ")), None)
            self.assertTrue(line, p.stdout[-2000:] + p.stderr[-2000:])
            seen = json.loads(line[12:])
            self.assertEqual((p.returncode, seen["left_out"]), (0, []), seen)
            rows[where] = {r["name"]: r["stree"] for r in map(json.loads, (where / seen["rows"]).read_text().splitlines())}
        self.assertEqual((fresh / mine).read_text(), OWN)
        self.assertEqual(subprocess.run(["git", "-C", str(fresh), "log", "-1", "--format=%H"], capture_output=True, text=True).stdout.strip(), head)
        self.assertEqual({n: rows[fresh].get(n) for n in ("Cascade.Stove.boils", "Cascade.Stove.boils_pos")},
                         {n: rows[self.repo][n] for n in ("Cascade.Stove.boils", "Cascade.Stove.boils_pos")}, "each statement is what it was")


if __name__ == "__main__":
    unittest.main()
