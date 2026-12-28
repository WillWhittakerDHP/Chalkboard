#!/usr/bin/env python3
"""python3 scripts/tests/releases_test.py: versions from what changed, in a small repository of its own."""
import importlib.util, json, subprocess, sys, tempfile, unittest
from pathlib import Path

spec = importlib.util.spec_from_file_location("releases", Path(__file__).resolve().parents[1] / "releases.py")
R = importlib.util.module_from_spec(spec); spec.loader.exec_module(R)
TOOL = "@mcp.tool()\ndef a(x, y=1): ...\n"


class Software(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory(); self.addCleanup(d.cleanup)
        self.top = Path(d.name); self.run_git("init", "-q", "-b", "main"); self.git = R.Git(self.top)
        self.entry = {"name": "S", "version": "1.0.0", "paths": ["srv/", "db/"], "interface": {"tools": "srv", "migrations": "db"}}
        self.first = self.commit({"srv/a.py": TOOL, "db/1.sql": "one", "other.txt": "o"})

    def run_git(self, *a):
        return subprocess.run(["git", "-C", str(self.top), "-c", "user.name=t", "-c", "user.email=t@t", *a], check=True, capture_output=True, text=True).stdout.strip()

    def commit(self, files=(), **entry):
        self.entry.update(entry)
        for name, text in {**dict(files), "VERSIONS.json": json.dumps({"software": {"s": self.entry}})}.items():
            p = self.top / name; p.parent.mkdir(exist_ok=True)
            p.write_text(text) if text is not None else p.unlink()
        self.run_git("add", "-A"); self.run_git("commit", "-q", "--allow-empty", "-m", "x")
        return self.run_git("rev-parse", "HEAD")

    def now(self):
        return R.software(self.git)["s"]

    def test_a_release_is_the_commit_that_set_the_version(self):
        self.assertEqual((self.now()["is"], self.now()["released_at"], self.now()["next"]), ("1.0.0", self.first, "1.0.0"))
        self.commit({"other.txt": "p"})
        self.assertEqual((self.now()["is"], self.now()["level"]), ("1.0.0", "none"))              # nothing of it changed
        c = self.commit({"srv/b.py": "b = 1"})
        self.assertEqual((self.now()["is"], self.now()["next"]), (f"1.0.0+1.g{c[:12]}", "1.0.1"))

    def test_levels(self):
        for files, level in (({"srv/a.py": TOOL + "# said better\n"}, "patch"), ({"srv/a.py": TOOL.replace("y=1", "y=1, z=2")}, "minor"),
                             ({"srv/b.py": TOOL.replace("def a", "async def b")}, "minor"), ({"db/2.sql": "two"}, "minor"),
                             ({"srv/a.py": TOOL.replace("x, y=1", "x")}, "major"), ({"srv/a.py": TOOL.replace("y=1", "y")}, "major"),
                             ({"srv/a.py": "a = 1"}, "major"), ({"db/1.sql": "uno"}, "major"), ({"db/1.sql": None}, "major")):
            self.commit(files); self.assertEqual(self.now()["level"], level, files)
            self.run_git("reset", "-q", "--hard", self.first)

    def test_a_version_too_low_is_refused(self):
        self.commit({"db/2.sql": "two"}, version="1.0.1"); self.assertIn("call for 1.1.0", R.check(self.git)[0])
        self.run_git("reset", "-q", "--hard", self.first)
        c = self.commit({"db/2.sql": "two"}, version="2.0.0")
        self.assertEqual((R.check(self.git), [r["version"] for r in R.table(self.git)]), ([], ["2.0.0", "1.0.0"]))
        self.assertEqual(self.now()["released_at"], c)

    def test_a_malformed_component(self):
        self.commit(version="1.0"); self.assertIn("three numbers", R.check(self.git)[0])


class Manifest(unittest.TestCase):
    def test_what_is_left_out_must_not_be_imported(self):
        whole = R.manifest(); self.assertTrue(whole["closed"]); self.assertEqual(whole["over"], json.loads((R.REPO / "VERSIONS.json").read_text())["cascade"]["active_release"])
        root = next(r for r in whole["roots"] if r.startswith("CascadeMemory."))
        less = R.manifest([root]); self.assertTrue(less["closed"]); self.assertNotEqual(less["modules_sha256"], whole["modules_sha256"])
        _, _, graph, _, _, name = R.sources(R.REPO)
        used = next(name[d] for ds in graph.values() for d in ds)
        cut = R.manifest([used]); self.assertFalse(cut["closed"]); self.assertTrue(all(x["left_out"] for x in cut["unresolved_imports"]))
        with self.assertRaises(R.Problem):
            R.manifest(["No.Such"])

    def test_a_candidate_is_the_release_and_the_corpus_the_same_each_time(self):
        made = []
        planted = R.REPO / "CascadeMemory/PlantedByATest.lean"            # Git ignores it, so nothing says the tree is not clean
        exclude = Path(R.Git(R.REPO)("rev-parse", "--path-format=absolute", "--git-path", "info/exclude").strip())
        kept = exclude.read_bytes() if exclude.is_file() else None
        self.addCleanup(lambda: exclude.unlink() if kept is None else exclude.write_bytes(kept))
        self.addCleanup(planted.unlink)
        exclude.parent.mkdir(parents=True, exist_ok=True)
        exclude.write_bytes((kept or b"") + b"\n/CascadeMemory/PlantedByATest.lean\n")
        planted.write_text("import Mathlib\n")
        with tempfile.TemporaryDirectory() as t:
            for d in ("one", "two"):
                made.append(R.candidate("9.9.9-rc.1", Path(t) / d))
            one, two = (Path(t) / d for d in ("one", "two"))
            files = {p.relative_to(one).as_posix(): p.read_bytes() for p in one.rglob("*") if p.is_file()}
            self.assertEqual(files, {p.relative_to(two).as_posix(): p.read_bytes() for p in two.rglob("*") if p.is_file()})
            listed = dict(reversed(x.split("  ./")) for x in files["NATIVE_MANIFEST.sha256"].decode().splitlines())
            self.assertEqual(set(files) - {"NATIVE_MANIFEST.sha256"}, {"NATIVE/" + n for n in listed})
            f = json.loads((R.REPO / "VERSIONS.json").read_text())["foundations"][made[0]["over"]]
            with R.zipfile.ZipFile(R.REPO / f["archive"]) as z:                # what is adopted is carried as it is
                own = [n for n in z.namelist() if n.startswith("NATIVE/") and not R.CORPUS.match(n)]
                self.assertLessEqual({n for n in own if files[n] != z.read(n)}, {"NATIVE/BOOK/SOURCES.sha256", "NATIVE/LEAN/lakefile.toml"})
            corpus = [n for n in files if n.startswith("NATIVE/LEAN/CascadeMemory/")]
            self.assertEqual(len(corpus), made[0]["corpus"]["modules"])
            self.assertEqual(files["NATIVE/LEAN/CorpusAudit.lean"].decode().count("\nimport CascadeMemory."), len(corpus))
            self.assertFalse([n for n in corpus if "/consolidation/" in n or "/Controls/" in n])
            with self.assertRaises(R.Problem):
                R.candidate("9.9.9-rc.1", one)
            with self.assertRaises(R.Problem):
                R.candidate("9.9", Path(t) / "three")
            final = R.candidate("9.9.9", Path(t) / "final")                      # the edition itself: a candidate but for what it is called
            differ = {n for n in files if (Path(t) / "final" / n).read_bytes() != files[n]}
            self.assertEqual((differ, final["standing"][:8]), ({"NATIVE/EDITION.json", "NATIVE_MANIFEST.sha256"}, "edition:"))
            self.assertFalse([n for n in files if "PlantedByATest" in n])
            other = Path(t) / "repo"
            subprocess.run(["git", "clone", "-q", "--shared", str(R.REPO), str(other)], check=True)
            (other / "scripts/releases.py").write_text("# another packager\n")
            subprocess.run(["git", "-C", str(other), "-c", "user.name=F", "-c", "user.email=f@example.invalid", "commit", "-qam", "x"], check=True)
            with self.assertRaises(R.Problem):
                R.candidate("9.9.9-rc.1", Path(t) / "four", other)

    def test_an_edition_over_one_that_holds_the_corpus_takes_the_corpus_of_its_own_commit(self):
        with tempfile.TemporaryDirectory() as t:
            repo, t = Path(t) / "repo", Path(t)
            subprocess.run(["git", "clone", "-q", "--shared", str(R.REPO), str(repo)], check=True)
            git = lambda *a: subprocess.run(["git", "-C", str(repo), "-c", "user.name=F", "-c", "user.email=f@example.invalid", *a], check=True)  # noqa: E731
            (repo / "scripts/releases.py").write_bytes(Path(R.__file__).read_bytes())
            git("add", "-A"); git("commit", "-q", "--allow-empty", "-m", "the packager under test")
            first = R.candidate("9.9.9-rc.1", t / "first", repo)
            archive = repo / "sources/first.zip"
            with R.zipfile.ZipFile(archive, "w", R.zipfile.ZIP_DEFLATED) as z:
                for p in sorted((t / "first").rglob("*")):
                    if p.is_file():
                        z.write(p, p.relative_to(t / "first").as_posix())
            v = json.loads((repo / "VERSIONS.json").read_text())
            c, base = v["cascade"], v["cascade"]["active_release"]
            v["foundations"]["9.9.9"] = {**v["foundations"][c["releases"][base]["source"]], "archive": "sources/first.zip",
                                         "archive_sha256": R.hashlib.sha256(archive.read_bytes()).hexdigest(), "native_manifest_sha256": first["native_manifest_sha256"]}
            c["releases"]["9.9.9"] = {**c["releases"][base], "source": "9.9.9"}
            c["active_release"] = "9.9.9"
            (repo / "VERSIONS.json").write_text(json.dumps(v))
            _, _, graph, _, _, _ = R.sources(R.REPO)
            gone = min(set(graph) - {d for ds in graph.values() for d in ds})           # one that no other imports
            (repo / "CascadeMemory" / gone).unlink()
            git("add", "-A"); git("commit", "-q", "-m", "the first stands as adopted, and one module goes")
            second = R.candidate("9.10.0-rc.1", t / "second", repo)
            read = lambda d: {p.relative_to(d).as_posix(): p.read_bytes() for p in d.rglob("*") if p.is_file()}  # noqa: E731
            one, two, module = read(t / "first"), read(t / "second"), f"NATIVE/LEAN/CascadeMemory/{gone}"
            self.assertEqual((second["over"], second["adopted"]["archive_sha256"]), ("9.9.9", v["foundations"]["9.9.9"]["archive_sha256"]))
            self.assertEqual((second["adopted"]["modules"], second["corpus"]["modules"]), (first["adopted"]["modules"], first["corpus"]["modules"] - 1))
            self.assertEqual(one.keys() - two.keys(), {module})
            self.assertEqual({n for n in two if one.get(n) != two[n]}, {"NATIVE_MANIFEST.sha256", "NATIVE/EDITION.json", "NATIVE/BOOK/SOURCES.sha256", "NATIVE/LEAN/CorpusAudit.lean"})


if __name__ == "__main__":
    unittest.main()
