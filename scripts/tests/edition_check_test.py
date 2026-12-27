"""A candidate edition is accepted for what the commit it names holds, and for nothing else (scripts/edition_check.py).

    python3 -I scripts/tests/edition_check_test.py

Each case spoils a candidate that the packager wrote and then writes its manifest anew, so that it agrees with itself.
"""
import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "scripts"))
sys.dont_write_bytecode = True
import edition_check as E  # noqa: E402


def packaged(repo, out):
    return subprocess.run([sys.executable, "-I", "-B", str(repo / "scripts/releases.py"), "candidate", "9.9.9-rc.1", str(out)], capture_output=True, text=True)


class Edition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = Path(tempfile.mkdtemp())
        cls.repo, cls.out = cls.tmp / "repo", cls.tmp / "out"
        for a in (["clone", "-q", "--shared", str(REPO), str(cls.repo)], ["-C", str(cls.repo), "config", "user.name", "t"], ["-C", str(cls.repo), "config", "user.email", "t@example.invalid"]):
            subprocess.run(["git", *a], check=True)
        p = packaged(cls.repo, cls.out)
        assert p.returncode == 0, p.stdout + p.stderr
        cls.lean = cls.out / "NATIVE/LEAN"
        cls.modules = sorted(p for p in (cls.lean / "CascadeMemory").rglob("*.lean"))

    @classmethod
    def tearDownClass(cls):
        shutil.rmtree(cls.tmp)

    def verdict(self, where=None, **k):
        return E.check(where or self.out, self.repo, **k)

    def spoiled(self, expect, *paths, how, again=False):
        """The problems of the candidate after `how`, with a manifest written anew; then everything is put back."""
        keep = {p: p.read_bytes() if p.is_file() else None for p in (*paths, self.out / "NATIVE_MANIFEST.sha256")}
        try:
            how()
            rows = sorted((p.relative_to(self.out / "NATIVE").as_posix(), hashlib.sha256(p.read_bytes()).hexdigest())
                          for p in (self.out / "NATIVE").rglob("*") if p.is_file() and not p.is_symlink())
            (self.out / "NATIVE_MANIFEST.sha256").write_text("".join(f"{d}  ./{n}\n" for n, d in rows))
            r = self.verdict(again=again)
        finally:
            for p, b in keep.items():
                p.unlink(missing_ok=True)
                if b is not None:
                    p.write_bytes(b)
        self.assertFalse(r["holds"], expect)
        self.assertTrue(any(expect in x for x in r["problems"]), (expect, r["problems"]))
        return r["problems"]

    def test_what_the_commit_holds_is_accepted_and_says_what_it_does_not_show(self):
        self.assertIsNone(self.verdict(again=False)["holds"])
        r = self.verdict()
        self.assertEqual(r["problems"], [])
        self.assertIn("that it builds", r["not_established"])

    def test_an_edition_over_one_that_holds_the_corpus(self):
        with tempfile.TemporaryDirectory() as t:
            repo, out, archive = Path(t) / "repo", Path(t) / "out", "sources/first.zip"
            subprocess.run(["git", "clone", "-q", "--shared", str(self.repo), str(repo)], check=True)
            with E.zipfile.ZipFile(repo / archive, "w", E.zipfile.ZIP_DEFLATED) as z:
                for p in sorted(self.out.rglob("*")):
                    if p.is_file():
                        z.write(p, p.relative_to(self.out).as_posix())
            v = json.loads((repo / "VERSIONS.json").read_text())
            c, base = v["cascade"], v["cascade"]["active_release"]
            v["foundations"]["9.9.8"] = {**v["foundations"][c["releases"][base]["source"]], "archive": archive, "archive_sha256": E.sha((repo / archive).read_bytes()),
                                         "native_manifest_sha256": E.sha((self.out / "NATIVE_MANIFEST.sha256").read_bytes())}
            c["releases"]["9.9.8"], c["active_release"] = {**c["releases"][base], "source": "9.9.8"}, "9.9.8"
            (repo / "VERSIONS.json").write_text(json.dumps(v))
            graph = {p.relative_to(self.lean).as_posix() for p in self.modules}
            used = {d.replace(".", "/") + ".lean" for p in self.modules for d in E.imports(p.read_text())}
            gone = min(graph - used)
            (repo / gone).unlink()
            for a in (["add", "-A", "-f", "sources", "VERSIONS.json", "CascadeMemory"], ["-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-qm", "over the first"]):
                subprocess.run(["git", "-C", str(repo), *a], check=True)
            p = packaged(repo, out)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            r = E.check(out, repo)
            self.assertEqual((r["holds"], r["problems"]), (True, []))
            (out / "NATIVE/LEAN" / gone).write_bytes((self.lean / gone).read_bytes())       # what the first held and the commit does not
            self.assertTrue(any("not that commit's" in x for x in E.check(out, repo, False)["problems"]))

    def test_each_kind_of_change_is_found_though_the_manifest_agrees(self):
        m, n = self.modules[0], self.modules[1]
        adopted = next(p for p in (self.lean / "Cascade").rglob("*.lean"))
        lake, audit, doc = self.lean / "lakefile.toml", self.lean / "CorpusAudit.lean", self.out / "NATIVE/EDITION.json"
        more = lambda p, t: lambda: p.write_text(p.read_text() + t)  # noqa: E731

        def pin(change):
            def do():
                d = json.loads(doc.read_text()); change(d); doc.write_text(json.dumps(d))
            return do
        name = "import CascadeMemory." + m.relative_to(self.lean / "CascadeMemory").as_posix()[:-5].replace("/", ".") + "\n"

        def drop():
            m.unlink(); audit.write_text(audit.read_text().replace(name, "", 1))
        self.spoiled("not that commit's", m, how=more(m, "-- x\n"))
        self.spoiled("adopted release are missing or changed", adopted, how=more(adopted, "-- x\n"))
        self.spoiled("adopted release are missing or changed", adopted, how=adopted.unlink)
        self.assertTrue(any("left out" in x for x in self.spoiled("left out", m, audit, how=drop)))
        self.spoiled("audit leaves out", audit, how=lambda: audit.write_text(audit.read_text().replace(name, "", 1)))
        new = self.lean / "CascadeMemory/Ce46New.lean"
        self.spoiled("not that commit's", new, how=lambda: new.write_text("theorem x : True := trivial\n"))
        shadow = self.lean / "Mathlib.lean"
        self.spoiled("upstream", shadow, how=lambda: shadow.write_text(""))
        twin = n.with_stem(n.stem.swapcase())
        self.spoiled("second place", twin, how=lambda: twin.write_bytes(n.read_bytes()))
        self.spoiled("resolve nowhere", m, how=lambda: m.write_text("import CascadeMemory.Ce46Nowhere\n" + m.read_text()))
        self.spoiled("project was changed", lake, how=more(lake, 'moreLeanArgs = ["-DwarningAsError=false"]\n'))
        chain = self.lean / "lean-toolchain"
        self.spoiled("Lean or Mathlib", chain, how=lambda: chain.write_text("leanprover/lean4:v4.37.1\n"))
        self.spoiled("Lean or Mathlib", doc, how=pin(lambda d: d["mathlib"].update(rev="0" * 40)))
        self.spoiled("not the registry's", doc, how=pin(lambda d: d["adopted"].update(archive_sha256="0" * 64)))
        self.spoiled("instrument", doc, how=pin(lambda d: d["made_with"].update(packager_sha256="0" * 64)))
        # what only the packager can decide: its audit, its project and its pins
        what = "made again from that commit it differs"
        self.spoiled(what, audit, how=more(audit, "\naxiom cheat : False\n"), again=True)
        lib = 'globs = ["CascadeMemory.+"]\n'
        self.spoiled(what, lake, how=lambda: lake.write_text(lib + lake.read_text().replace(lib, "")), again=True)
        self.spoiled(what, doc, how=pin(lambda d: d.update(standing="adopted")), again=True)
        self.assertEqual(self.verdict()["problems"], [])

    def test_a_manifest_that_was_not_written_anew_and_things_it_does_not_list(self):
        m = self.modules[0]
        keep = m.read_bytes()
        m.write_bytes(keep + b"\n")
        self.assertTrue(any(x.startswith("the manifest and the files differ") for x in self.verdict()["problems"]))
        m.write_bytes(keep)
        page = self.out / "README.md"
        page.write_text("adopted\n")
        self.assertTrue(any(x.startswith("beside NATIVE") for x in self.verdict(again=False)["problems"]))
        page.unlink()
        link = self.lean / "Link.lean"
        link.symlink_to(m)
        self.assertTrue(any(x.startswith("links") for x in self.verdict()["problems"]))
        link.unlink()

    def test_what_a_packager_could_take_from_a_working_tree(self):
        """Files that Git does not report, and a packager that is not the commit's: the candidate names a commit it was not made from."""
        m = next(p for p in sorted((self.repo / "CascadeMemory").rglob("*.lean")) if "consolidation" not in p.parts)
        rel = m.relative_to(self.repo).as_posix()
        git = lambda *a: subprocess.run(["git", "-C", str(self.repo), *a], check=True, capture_output=True)  # noqa: E731
        hidden, tool = self.repo / "CascadeMemory/Ce46Hidden.lean", self.repo / "scripts/releases.py"
        exclude = self.repo / ".git/info/exclude"

        def ignored():
            exclude.write_text("Ce46Hidden.lean\n"); hidden.write_text("theorem x : True := trivial\n")

        def unwatched():
            git("update-index", "--assume-unchanged", rel); m.write_text(m.read_text() + "-- x\n")
        for how, back in ((ignored, lambda: (hidden.unlink(), exclude.write_text(""))),
                          (unwatched, lambda: git("update-index", "--no-assume-unchanged", rel)),
                          (lambda: tool.write_text(tool.read_text().replace("adopted by nobody", "adopted")), lambda: None)):
            out = self.tmp / "from-tree"
            how()
            p = packaged(self.repo, out)
            back(); git("checkout", "-q", ".")
            if p.returncode == 0:                      # refusing to write it is as good, and so is leaving the tree's own out of it
                clean = (out / "NATIVE_MANIFEST.sha256").read_bytes() == (self.out / "NATIVE_MANIFEST.sha256").read_bytes()
                self.assertEqual(self.verdict(out)["holds"], clean)
            shutil.rmtree(out, ignore_errors=True)

    def test_what_cannot_be_looked_up_is_not_a_pass(self):
        empty = self.tmp / "empty"
        subprocess.run(["git", "init", "-q", str(empty)], check=True)
        p = subprocess.run([sys.executable, "-I", "-B", str(REPO / "scripts/edition_check.py"), str(self.out), "--repo", str(empty)], capture_output=True, text=True)
        self.assertEqual((p.returncode, json.loads(p.stdout)["holds"]), (2, None))


if __name__ == "__main__":
    unittest.main()
