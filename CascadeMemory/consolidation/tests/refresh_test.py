"""refresh.py without Lean: which failures are the sources' own and which mean the build itself was not whole, and
that every file an edition is made by exists.  A full run is made where Lean is (README, Refresh)."""
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))
import refresh as R  # noqa: E402
import tree as T  # noqa: E402


def failed(text, code=1):
    return {"ok": False, "state": "failed", "exit": code, "errors": [{"data": text}]}


class NotTheSources(unittest.TestCase):
    def setUp(self):
        self.graph = T.graph
        T.graph = lambda root=None: ({}, {"A.lean": ["Mathlib.Order.Basic"], "B.lean": ["Mathlib.Order.Basic"]}, {})

    def tearDown(self):
        T.graph = self.graph

    def test_a_missing_library_is_not_a_broken_file(self):
        gone = failed("object file '/x/Mathlib/Order/Basic.olean' of module Mathlib.Order.Basic does not exist")
        bad = R.not_the_sources({"A.lean": gone, "B.lean": failed("unknown identifier 'foo'")})
        self.assertEqual(bad, {"A.lean": "Mathlib.Order.Basic is not installed"})

    def test_an_import_nobody_wrote_down_is_the_files_own_error(self):
        wrong = failed("object file '/x/Cascade/Nope.olean' of module Cascade.Nope does not exist")
        self.assertEqual(R.not_the_sources({"A.lean": wrong}), {})

    def test_a_stopped_compiler_is_not_a_verdict(self):
        rows = {"A.lean": failed("", -9), "B.lean": failed("timeout after 3600s", 124)}
        self.assertEqual(set(R.not_the_sources(rows)), {"A.lean", "B.lean"})

    def test_ordinary_outcomes_pass(self):
        rows = {"A.lean": {"ok": True}, "B.lean": {"ok": False, "state": "blocked", "blocked_by": ["C.lean"]}}
        self.assertEqual(R.not_the_sources(rows), {})


class Outputs(unittest.TestCase):
    def test_when_it_was_made_is_not_part_of_what_was_made(self):
        with tempfile.TemporaryDirectory() as d:
            got = []
            for name, at, count in (("a", "09:00", 1), ("b", "10:00", 1), ("c", "10:00", 2)):
                index = pathlib.Path(d) / name / "index"
                index.mkdir(parents=True)
                T.write_json(index / "META.json", {"generated_at": at, "count": count})
                T.write_json(index / "families.json", {})
                T.write_json(index.parent / "POPULATION.json", {"generated_at": at, "count": count})
                got.append(R.output_digest("index", [index, index.parent / "POPULATION.json"]))
            self.assertEqual(got[0], got[1])
            self.assertNotEqual(got[1], got[2])


class Headers(unittest.TestCase):
    def test_a_files_first_module_comment_is_its_header(self):
        import facts
        with tempfile.TemporaryDirectory() as d:
            for n, t in (("a", "import X\n/-! # Merging\nTwo runs. -/\n/-! later -/"), ("b", "/-- a docstring -/\ntheorem t : True := trivial")):
                (pathlib.Path(d) / f"{n}.lean").write_text(t)
            self.assertEqual(facts.headers({"a.lean", "b.lean", "Elsewhere:c.lean"}, d), {"a.lean": "# Merging\nTwo runs."})


class Provenance(unittest.TestCase):
    def test_a_comparison_is_made_again_for_another_base(self):
        with tempfile.TemporaryDirectory() as d:
            one, two = (pathlib.Path(d) / n for n in ("one", "two"))
            for at in (one, two):
                at.mkdir()
                (at / "reading.json.gz").write_bytes(at.name.encode())
            said = [R.named("comparison", "r", *x) for x in ((), (one,), (two,), (one, two / "reading.json.gz"))]
            self.assertEqual(len({T.digest_obj(x) for x in said}), 4)
            (two / "reading.json.gz").write_bytes(b"one")                       # the same reading elsewhere is the same base
            self.assertEqual(R.named("comparison", "r", two), said[1])
        self.assertEqual(R.named("index", "r", "x"), {"revision": "r"})
        self.assertEqual(R.named("facts", "r", "x"), {})

    def test_the_adopted_corpus_is_read_once_and_may_fail(self):
        with tempfile.TemporaryDirectory() as d:
            d, ran, broken = pathlib.Path(d), [], []
            (d / "build").mkdir()

            def run(tool, *args, **kw):
                ran.append(args[0])
                if args[0] in broken:
                    raise R.Failed("no memory")
                if args[0] == "read":
                    pathlib.Path(args[args.index("--out") + 1]).write_bytes(args[args.index("--revision") + 1].encode())
                else:
                    T.write_json(d / "build/BUILD.json", {})

            def build(held, adopted=d, on="b", out=d / "out"):
                ran.clear()
                with mock.patch.object(R.assess, "edition_held", lambda repo: held):
                    R.build(out, "r", foundation_build=on, adopted=adopted, stop_after="tree", log=said.append)
                return list(ran)
            said = []
            with mock.patch.multiple(R, DATA=d, run=run, whole=lambda root=None: None), mock.patch.object(T, "OUT", d / "build"):
                self.assertEqual(build("A"), ["read", "build"])                      # before this revision, which the build is left at
                with mock.patch.object(R, "output_digest", wraps=R.output_digest) as digest:
                    self.assertEqual(build("A"), ["build"])
                    self.assertEqual([c.args[0] for c in digest.call_args_list].count("adopted"), 1)
                self.assertEqual(build("A", on="c"), ["read", "build"])
                self.assertEqual(build("B", on="c"), ["read", "build"])
                with mock.patch.object(R, "made_by", lambda stage: {"code": "another reader"}):
                    self.assertEqual(build("B", on="c"), ["read", "build"])
                self.assertEqual(build("B", adopted=None), ["build"])
                broken.append("read")
                self.assertEqual(build("C"), ["read", "build"])
                self.assertIn("adopted: failed, and the edition is made without it", said)

    def test_every_recorded_input_exists(self):
        for stage, (code, config, reads) in R.STAGES.items():
            for name in code + config:
                self.assertIsNotNone(R.digest_path(R.path_of(name)), f"{stage}: {name}")
            self.assertTrue(set(reads) <= set(R.STAGES))

    def test_the_key_names_every_stage(self):
        self.assertEqual(set(R.key()["stages"]), set(R.STAGES))


if __name__ == "__main__":
    unittest.main()
