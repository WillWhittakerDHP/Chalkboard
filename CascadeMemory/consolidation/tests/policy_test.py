#!/usr/bin/env python3
"""policy.py on fabricated dumps: named cases of every verdict, a file read over an edition against the same file inside
one dump, and verdicts and routes against enumeration.

    python3 CascadeMemory/consolidation/tests/policy_test.py           (no Lean)
"""
import collections
import contextlib
import io
import json
import pathlib
import random
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent))
import incidence as I  # noqa: E402
import policy as P  # noqa: E402
from incidence_test import fabricate, small, write  # noqa: E402


class Policy(unittest.TestCase):
    def ask(self, td, units, entries, bans=(), permit=(), outside=(), digests=None, copies=False, left=(), require=()):
        dump = write(pathlib.Path(td) / str(len(list(pathlib.Path(td).iterdir()))) / "dump", *small(units, left))
        inc = I.Incidence(of=I.records(dump))
        return P.audit(inc, entries, [(str(b), b if isinstance(b, list) else [b]) for b in bans], list(permit), list(outside), digests, copies, require=require)

    U = {"research:A": ((), [("rival", "definition", [], ["Nat.add"], None), ("basis", "definition", [], [], None),
                             ("rival.match_1", "definition", ["rival"], [], "rival"), ("twin", "definition", [], ["Nat.add"], None)]),
         "research:B": (["research:A"], [("stated", "theorem", ["rival"], [], None),                 # harmless proof, banned statement
                                         ("proved", "theorem", ["basis"], ["rival"], None),
                                         ("through", "theorem", ["basis"], ["proved"], None),          # two steps away
                                         ("by_part", "theorem", [], ["rival.match_1"], None),
                                         ("clean", "theorem", ["basis"], ["Classical.choice"], None),
                                         ("copy", "theorem", [], ["twin"], None),
                                         ("quoted", "definition", [], ["basis"], None, "rival"),
                                         ("both", "theorem", ["basis"], ["rival"], None)])}

    def test_admitted_refused_with_the_route_or_unknown(self):
        with tempfile.TemporaryDirectory() as td:
            got = {r["entry"]: r for r in self.ask(td, self.U, ["stated", "proved", "through", "by_part", "clean", "rival"], ["rival"])["entries"]}
            self.assertEqual({n: r["verdict"] for n, r in got.items()},
                             {"stated": "refused", "proved": "refused", "through": "refused", "by_part": "refused", "clean": "admitted", "rival": "refused"})
            # a statement that names it is refused by its type, whatever the proof
            self.assertEqual(got["stated"]["refused_by"][0]["by_the_entry's"], ["type"])
            self.assertEqual(got["proved"]["refused_by"][0]["by_the_entry's"], ["value"])
            self.assertEqual([s["constant"] for s in got["through"]["refused_by"][0]["route"]], ["through", "proved", "rival"])
            # a part Lean generated for it is the banned declaration's
            self.assertEqual(got["by_part"]["refused_by"][0]["route"][-1], {"constant": "rival.match_1", "belongs_to": "rival", "named_in_the": "value"})
            self.assertEqual(got["rival"]["refused_by"][0]["by_the_entry's"], ["name"])
            self.assertEqual(got["clean"]["rests_on"], {"constants": 1, "of_them_generated": 0, "written_declarations": 1, "outside_the_population": 1})
            # units that were not read: nothing refuses it, and that is not admission
            got = self.ask(td, {**self.U, "research:C": ((), [("x", "definition", [], [], None)])}, ["clean", "proved"], ["rival"], left=["research:C"])["entries"]
            self.assertEqual([(r["verdict"], bool(r.get("unknown_because"))) for r in got], [("unknown", True), ("refused", False)])

    def test_one_edition_is_read_though_another_is_served_meanwhile(self):
        """34-V21.  In one edition E rests on L, a copy of the banned F; in the other on K, the copy there.  Each refuses E.
        The served edition changes after the incidence was read and before the facts: the answer is still the first's."""
        with tempfile.TemporaryDirectory() as td:
            td = pathlib.Path(td)
            for key, on, plain in (("left", "L", "K"), ("right", "K", "L")):
                units = {"research:B": ((), [("F", "definition", [], [], None), ("L", "definition", [], [], None), ("K", "definition", [], [], None),
                                             ("E", "theorem", [], [on], None)])}
                I.build(write(td / key / "dump", *small(units)), td / key / "incidence", log=lambda *_: None)
                (td / key / "facts").mkdir()
                (td / key / "facts/facts.jsonl").write_text("".join(json.dumps(
                    {"name": n, "module": "B", "digests": {"closure": "same" if n in ("F", on) else "own-" + n}}) + "\n" for n in ("F", "L", "K", "E")))
            module = I.Incidence(td / "left/incidence").docs[0]["module"]
            for key in ("left", "right"):
                f = td / key / "facts/facts.jsonl"
                f.write_text(f.read_text().replace('"module": "B"', f'"module": {json.dumps(module)}'))
            real = P.Incidence
            for first, then in (("left", "right"), ("right", "left")):
                link = td / "current"
                link.unlink(missing_ok=True)
                link.symlink_to(td / first)

                def switching(d=None, *a, **k):
                    inc = real(d, *a, **k)
                    link.unlink()
                    link.symlink_to(td / then)
                    return inc
                P.Incidence = switching
                out = io.StringIO()
                try:
                    with contextlib.redirect_stdout(out):
                        P.main(["E", "--dir", str(link / "incidence"), "--ban", "F", "--copies"])
                finally:
                    P.Incidence = real
                got = json.loads(out.getvalue())["entries"][0]
                self.assertEqual((got["verdict"], got["refused_by"][0]["route"][-1]["constant"]), ("refused", "L" if first == "left" else "K"), first)

    def test_what_was_compared_is_what_is_read_while_names_move(self):
        """34-V28, 34-V31.  Two places as in V21: E rests on L, a copy of the banned F, in one, and on K, the copy there,
        in the other; each refuses E.  The name the caller gave leads to the other place once the dump is loaded, once
        the incidence is, or once the facts handed over were found to be of its compilation.  The answer is the first's."""
        with tempfile.TemporaryDirectory() as td:
            td = pathlib.Path(td)
            for key, on in (("left", "L"), ("right", "K")):
                units = {"research:B": ((), [("F", "definition", [], [], None), ("L", "definition", [], [], None), ("K", "definition", [], [], None),
                                             ("E", "theorem", [], [on], None), (key, "definition", [], [], None)])}
                index, rows = small(units)
                for r in index.values():
                    r["key"] = key              # as the reader keys a unit by what was compiled: two compilations, two indexes
                dump = write(td / key / "dump", index, rows)
                I.build(dump, td / key / "incidence", log=lambda *_: None)
                module = I.Incidence(td / key / "incidence").docs[0]["module"]
                (td / key / "facts").mkdir()
                f = td / key / "facts/facts.jsonl"
                f.write_text("".join(json.dumps({"name": n, "module": module, "digests": {"closure": "same" if n in ("F", on) else "own-" + n}}) + "\n"
                                     for n in ("F", "L", "K", "E")))
                (td / key / "facts/FACTS.json").write_text(json.dumps({"dump": {"index": P.tree.file_sha(dump / "INDEX.json")},
                                                                         "files": {"facts.jsonl": P.tree.file_sha(f)}}))
            link = td / "current"

            def run(first, then, at, *args):
                link.unlink(missing_ok=True)
                link.symlink_to(td / first)
                real = getattr(P, at)

                def moving(*a, **k):
                    got = real(*a, **k)
                    link.unlink()
                    link.symlink_to(td / then)
                    return got
                setattr(P, at, moving)
                out = io.StringIO()
                try:
                    with contextlib.redirect_stdout(out):
                        P.main(["E", "--ban", "F", "--copies", *map(str, args)])
                finally:
                    setattr(P, at, real)
                got = json.loads(out.getvalue())["entries"][0]
                return got["verdict"], got["refused_by"][0]["route"][-1]["constant"]
            for first, then, copy in (("left", "right", "L"), ("right", "left", "K")):
                self.assertEqual(run(first, then, "records", "--dump", link / "dump"), ("refused", copy), first)
                for at in ("Incidence", "contents_of"):
                    self.assertEqual(run(first, then, at, "--dir", td / first / "incidence", "--facts", link / "facts/facts.jsonl"), ("refused", copy), (first, at))
                    self.assertEqual(run(first, then, at, "--dir", link / "incidence"), ("refused", copy), (first, at))
            # facts that had already become the other place's when the call began are another compilation's
            link.unlink()
            link.symlink_to(td / "right")
            with self.assertRaisesRegex(P.Refused, "another compilation"):
                P.main(["E", "--ban", "F", "--copies", "--dir", str(td / "left/incidence"), "--facts", str(link / "facts/facts.jsonl")])
            # and a dump is read by itself
            for extra in (["--file", "X.lean"], ["--dir", str(td / "left/incidence")]):
                with self.assertRaisesRegex(P.Refused, "by itself"):
                    P.main(["E", "--ban", "F", "--dump", str(td / "left/dump"), *extra])

    def test_rows_end_at_line_feeds_and_what_describes_them_is_read_or_refused(self):
        """34-V35, 34-V36.  A string of a row can hold U+2028, U+2029 or U+0085, which are not ends of rows.  A FACTS.json
        that cannot be read, or that describes another file, is not the silence of an edition written before it said."""
        with tempfile.TemporaryDirectory() as td:
            td = pathlib.Path(td)
            units = {"research:B": ((), [("F", "definition", [], [], None), ("L", "definition", [], [], None), ("E", "theorem", [], ["L"], None)])}
            dump = write(td / "ed/dump", *small(units))
            I.build(dump, td / "ed/incidence", log=lambda *_: None)
            module, here = I.Incidence(td / "ed/incidence").docs[0]["module"], P.tree.file_sha(dump / "INDEX.json")
            (td / "ed/facts").mkdir()
            f = td / "ed/facts/facts.jsonl"

            def rows(same="FL", doc="plain", end="\n"):
                f.write_bytes("".join(json.dumps({"name": n, "module": module, "doc": doc, "digests": {"closure": "same" if n in same else "own" + n}},
                                                 ensure_ascii=False) + end for n in "FLE").encode())
                return P.tree.file_sha(f)

            def verdict(*args):
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    P.main(["E", "--ban", "F", "--copies", *map(str, args)])
                return json.loads(out.getvalue())["entries"][0]["verdict"]
            said = td / "ed/facts/FACTS.json"
            for doc in ("First\u2028Second", "First\u2029Second", "First\u0085Second", "First Second"):
                for end in ("\n", "\r\n"):
                    said.write_text(json.dumps({"dump": {"index": here}, "files": {"facts.jsonl": rows(doc=doc, end=end)}}))
                    for args in (["--dir", td / "ed/incidence"], ["--dump", dump], ["--dir", td / "ed/incidence", "--facts", f]):
                        self.assertEqual(verdict(*args), "refused", (doc, end, args))
            # the edition's own FACTS.json described rows in which L is no copy; the rows there now say it is
            before = rows(same="F")
            said.unlink()
            self.assertEqual(verdict("--dir", td / "ed/incidence"), "admitted")       # no FACTS.json: the edition is trusted
            rows()
            for text, why in (("{", "cannot be read"), (json.dumps({"files": {"facts.jsonl": before}}), "is not the file"),
                              (json.dumps({"dump": {"index": here}, "files": {"facts.jsonl": before}}), "is not the file"),
                              (json.dumps([1]), "not in the form"), (json.dumps({"dump": {"index": here}}), "does not describe")):
                said.write_text(text)
                with self.assertRaisesRegex(P.Refused, why):
                    verdict("--dir", td / "ed/incidence")
            said.write_text(json.dumps({"files": {"facts.jsonl": rows()}}))           # written before it said its dump: trusted in an edition
            self.assertEqual(verdict("--dir", td / "ed/incidence"), "refused")

    def test_facts_name_the_dump_they_were_read_from(self):
        """34-V36.  facts.py is given a dump by a name that leads elsewhere once the index was read: the rows and the dump
        that FACTS.json names are still of the one place found at the start."""
        import facts as FA
        with tempfile.TemporaryDirectory() as td:
            td = pathlib.Path(td)
            for key in ("left", "right"):
                index, rows = small({"research:B": ((), [("F", "definition", [], [], None), (key, "definition", [], [], None)])})
                for r in index.values():
                    r["key"] = key
                write(td / key / "dump", index, rows)
            link = td / "live"
            link.symlink_to(td / "left")
            real, status = FA.tree.file_sha, FA.lean_status

            def then_moved(path):
                got = real(path)
                if pathlib.Path(path).name == "INDEX.json":
                    link.unlink()
                    link.symlink_to(td / "right")
                return got
            FA.tree.file_sha, FA.lean_status = then_moved, lambda *a, **k: ({}, {})
            try:
                FA.build(td / "out", link / "dump", log=lambda *_: None)
            finally:
                FA.tree.file_sha, FA.lean_status = real, status
            names = {json.loads(x)["name"] for x in (td / "out/facts.jsonl").read_text().splitlines()}
            self.assertEqual(json.loads((td / "out/FACTS.json").read_text())["dump"]["index"], real(td / "left/dump/INDEX.json"))
            self.assertTrue("left" in names and "right" not in names, names)

    def test_contents_are_taken_only_from_the_compilation_the_incidence_is_of(self):
        """34-V21.  L is a copy of the banned F and E rests on it.  Facts say so; whether they are believed depends on
        whether they say which dump they were written from, and on its being the one the incidence was read from."""
        with tempfile.TemporaryDirectory() as td:
            td = pathlib.Path(td)
            units = {"research:B": ((), [("F", "definition", [], [], None), ("L", "definition", [], [], None), ("E", "theorem", [], ["L"], None)])}
            dump = write(td / "ed/dump", *small(units))
            I.build(dump, td / "ed/incidence", log=lambda *_: None)
            module = I.Incidence(td / "ed/incidence").docs[0]["module"]

            def facts(d, of=None):
                d.mkdir(parents=True, exist_ok=True)
                (d / "facts.jsonl").write_text("".join(json.dumps(
                    {"name": n, "module": module, "digests": {"closure": "same" if n in "FL" else "own"}}) + "\n" for n in "FLE"))
                if of:
                    (d / "FACTS.json").write_text(json.dumps({"dump": {"index": of}, "files": {"facts.jsonl": P.tree.file_sha(d / "facts.jsonl")}}))
                return d / "facts.jsonl"

            def run(*args):
                out = io.StringIO()
                with contextlib.redirect_stdout(out):
                    P.main(["E", "--ban", "F", *map(str, args)])
                return json.loads(out.getvalue())
            here, other = P.tree.file_sha(dump / "INDEX.json"), "0" * 64
            ed = ["--dir", td / "ed/incidence"]
            # handed to it: believed when they name this dump, and only then
            got = run(*ed, "--copies", "--facts", facts(td / "mine", here))["entries"][0]
            self.assertEqual((got["verdict"], got["refused_by"][0]["route"][-1]["constant"]), ("refused", "L"))
            for d, of, why in (("others", other, "another compilation"), ("silent", None, "which compilation")):
                with self.assertRaisesRegex(P.Refused, why):
                    run(*ed, "--copies", "--facts", facts(td / d, of))
                got = run(*ed, "--facts", td / d / "facts.jsonl")          # without --copies: answered on names, and it says so
                self.assertEqual(got["entries"][0]["verdict"], "admitted")
                self.assertTrue(any("no content was read" in x and why in x for x in got["not_checked"]), got["not_checked"])
            # a file changed after FACTS.json described it is not that file
            f = facts(td / "edited", here)
            f.write_text(f.read_text().replace("own", "same"))
            with self.assertRaisesRegex(P.Refused, "is not the file"):
                run(*ed, "--copies", "--facts", f)
            # beside a dump: whatever was last built there, so they have to say
            facts(td / "ed/facts")
            with self.assertRaisesRegex(P.Refused, "which compilation"):
                run("--dump", dump, "--copies")
            # in an edition: its own unless they say otherwise
            self.assertEqual(run(*ed, "--copies")["entries"][0]["verdict"], "refused")
            facts(td / "ed/facts", here)
            self.assertEqual(run(*ed, "--copies")["entries"][0]["verdict"], "refused")
            self.assertEqual(run("--dump", dump, "--copies")["entries"][0]["verdict"], "refused")
            facts(td / "ed/facts", other)
            with self.assertRaisesRegex(P.Refused, "two compilations"):
                run(*ed, "--copies")

    def test_a_copy_is_known_by_the_content_it_has_in_its_own_unit(self):
        """34-V12.  F and L of unit B have one content, and E rests on L and K.  A unit that nothing imports and that has
        an L of its own, with other content, changes nothing about E; nor does one whose L is the copy and B's is not.
        Where the facts do not say which L has which content, or leave one out, the answer is not an admission."""
        B = {"research:B": ((), [("F", "definition", [], [], None), ("L", "definition", [], [], None), ("K", "definition", [], [], None),
                                 ("E", "definition", [], ["L", "K"], None)])}
        A = {"research:A": ((), [("L", "definition", [], [], None)])}
        policy = dict(bans=[["F", "K"]], permit=["L", "K"], outside=["Lib.*"], require=["K"], copies=True)
        dig = {("F", "B"): "one", ("L", "B"): "one", ("K", "B"): "k", ("E", "B"): "e"}
        with tempfile.TemporaryDirectory() as td:
            verdict = lambda units, d: self.ask(td, units, ["E"], digests=d, **policy)["entries"][0]  # noqa: E731
            self.assertEqual(verdict(B, dig)["verdict"], "refused")
            got = verdict({**A, **B}, {**dig, ("L", "A"): "other"})
            self.assertEqual((got["verdict"], got["refused_by"][0]["routes"][0][-1]["has_the_content_of"]), ("refused", "F"))
            self.assertEqual(verdict({**B, **A}, {**dig, ("L", "A"): "other"})["verdict"], "refused")
            # the other way round: the unrelated L is the copy, and E's own L is clean
            clean = {**dig, ("L", "B"): "mine", ("L", "A"): "one"}
            self.assertEqual([verdict(u, clean)["verdict"] for u in ({**A, **B}, {**B, **A})], ["admitted", "admitted"])
            # facts that give a content by name alone, where two constants have the name, bind neither
            got = verdict({**A, **B}, {"F": "one", "L": "one", "K": "k", "E": "e"})
            self.assertEqual(got["verdict"], "unknown")
            self.assertIn("L", got["unknown_because"][-1])
            self.assertEqual(verdict(B, {"F": "one", "L": "one", "K": "k", "E": "e"})["verdict"], "refused")
            # facts that leave out the copy, or the banned declaration itself, do not admit it
            got = verdict(B, {k: d for k, d in dig.items() if k[0] != "L"})
            self.assertEqual((got["verdict"], "no content in the facts given (L)" in got["unknown_because"][-1]), ("unknown", True))
            # 34-V17: so too when the entry is the copy itself
            self.assertEqual([self.ask(td, B, ["L"], ["F"], digests=d, copies=True)["entries"][0]["verdict"]
                              for d in (dig, {k: x for k, x in dig.items() if k[0] != "L"}, {k: x for k, x in dig.items() if k[0] != "F"})],
                             ["refused", "unknown", "unknown"])
            self.assertEqual(self.ask(td, B, ["K"], require=["K"], digests={}, copies=True)["entries"][0]["verdict"], "refused")
            got = verdict(B, {k: d for k, d in dig.items() if k[0] != "F"})
            self.assertEqual((got["verdict"], got["unknown_because"][0].startswith("F: banned")), ("unknown", True))
            # without --copies nothing of this is asked, and the twin is still named
            got = self.ask(td, {**A, **B}, ["E"], [["F", "K"]], digests={**dig, ("L", "A"): "other"})["entries"][0]
            self.assertEqual((got["verdict"], got["rests_on_the_content_of_something_banned_under_another_name"]),
                             ("admitted", [{"constant": "L", "has_the_content_of": "F"}]))

    def test_what_a_unit_not_read_could_hold_is_not_decided_and_nothing_rests_on_itself(self):
        """34-V12 (1) and (2).  E rests on M of a unit that was not read, and M on R.  That E does not reach R cannot be
        shown without the unit; a ban E meets in what was read is shown.  A leaf is not beneath itself."""
        U = {"research:R": ((), [("R", "definition", [], [], None), ("S", "definition", [], [], None)]),
             "research:Mid": (["research:R"], [("M", "definition", [], ["R"], None)]),
             "research:E": (["research:Mid", "research:R"], [("E", "definition", [], ["M"], None), ("E2", "definition", [], ["M", "S"], None)])}
        with tempfile.TemporaryDirectory() as td:
            got = self.ask(td, U, ["E"], require=["R"], left=["research:Mid"])["entries"][0]
            self.assertEqual((got["verdict"], "does_not_rest_on" in got), ("unknown", False))
            self.assertTrue(any(x.startswith("R: required, and not reached in what was read") for x in got["unknown_because"]))
            got = self.ask(td, U, ["E"], require=["R"])["entries"][0]
            self.assertEqual((got["verdict"], [x["constant"] for x in got["rests_on_what_is_required"][0]["route"]]), ("admitted", ["E", "M", "R"]))
            # what was read shows a violation, whatever the unit holds
            got = self.ask(td, U, ["E2"], ["S"], require=["R"], left=["research:Mid"])["entries"][0]
            self.assertEqual((got["verdict"], got["refused_by"][0]["ban"]), ("refused", "S"))
            # a constant that is not of the units read may be the unit's: outside the population is not shown, unless the basis bars it too
            got = self.ask(td, U, ["E"], outside=["Lib.*"], left=["research:Mid"])["entries"][0]
            self.assertEqual((got["verdict"], got["outside_constants_not_permitted"]["count"]), ("unknown", 1))
            self.assertEqual(self.ask(td, U, ["E"], permit=["R"], outside=["Lib.*"], left=["research:Mid"])["entries"][0]["verdict"], "refused")
            self.assertEqual(self.ask(td, U, ["E"], permit=["M"], outside=["Lib.*"], left=["research:Mid"])["entries"][0]["verdict"], "unknown")
            # nothing rests on itself
            got = self.ask(td, U, ["R", "M"], require=["R"])["entries"]
            self.assertEqual([(r["verdict"], r.get("is_itself_required"), r.get("does_not_rest_on")) for r in got],
                             [("refused", ["R"], ["R"]), ("admitted", None, None)])
            self.assertNotIn("is_itself_banned", json.dumps(got))
            self.assertEqual(self.ask(td, U, ["R"], ["R"])["entries"][0]["refused_by"][0]["route"], [{"constant": "R", "is_itself_banned": True}])

    def test_together_permitted_outside_and_under_another_name(self):
        with tempfile.TemporaryDirectory() as td:
            got = self.ask(td, self.U, ["both", "proved", "clean"], [["rival", "basis"], ["rival", "twin"]])["entries"]
            self.assertEqual([[b["ban"] for b in r.get("refused_by", ())] for r in got], [["['rival', 'basis']"], ["['rival', 'basis']"], []])
            self.assertEqual(len(got[0]["refused_by"][0]["routes"]), 2)
            # a basis that is given: what is not in it is named, with the route
            got = self.ask(td, self.U, ["clean", "proved", "by_part"], permit=["basis"])["entries"]
            self.assertEqual([(r["verdict"], r["outside_the_permitted"]["count"]) for r in got], [("admitted", 0), ("refused", 1), ("refused", 1)])
            got = self.ask(td, self.U, ["clean", "proved"], outside=["Nat.*"])["entries"]
            self.assertEqual([(r["verdict"], r["outside_constants_not_permitted"]["count"]) for r in got], [("refused", 1), ("admitted", 0)])
            # a ban on a Mathlib or Lean constant: naming it is seen, a route through other such constants is not
            got = self.ask(td, self.U, ["clean", "stated", "basis"], ["Classical.choice"])["entries"]
            self.assertEqual([r["verdict"] for r in got], ["refused", "unknown", "admitted"])
            self.assertIn("Classical.choice", got[1]["unknown_because"][0])
            self.assertTrue(got[0]["refused_by"][0]["route"][-1]["outside_the_population"])
            # the same content under another name: said, and barred only when asked
            dig = {**{n: "d-" + n for _, rows in self.U.values() for n, *_ in rows}, "rival": "d1", "twin": "d1", "basis": "d2"}
            one = self.ask(td, self.U, ["copy"], ["rival"], digests=dig)
            self.assertEqual(one["entries"][0]["verdict"], "admitted")
            self.assertEqual(one["entries"][0]["rests_on_the_content_of_something_banned_under_another_name"], [{"constant": "twin", "has_the_content_of": "rival"}])
            two = self.ask(td, self.U, ["copy"], ["rival"], digests=dig, copies=True)["entries"][0]
            self.assertEqual((two["verdict"], two["refused_by"][0]["route"][-1]["has_the_content_of"]), ("refused", "rival"))
            self.assertTrue(any("another name" in x for x in self.ask(td, self.U, ["copy"], ["rival"])["not_checked"]))
            # `rival.*` is rival and all under it, and a copy of anything under a banned namespace is known by its content
            got = self.ask(td, self.U, ["proved", "copy", "clean"], ["rival.*"], digests=dig, copies=True)["entries"]
            self.assertEqual([r["verdict"] for r in got], ["refused", "refused", "admitted"])
            self.assertEqual(self.ask(td, self.U, ["clean"], permit=["basis.*"], outside=["Classical.*"])["entries"][0]["verdict"], "admitted")
            # a name in a quotation is no dependence, and is said
            q = self.ask(td, self.U, ["quoted"], ["rival"])["entries"][0]
            self.assertEqual((q["verdict"], q["names_something_banned_only_as_a_literal"]), ("admitted", ["rival"]))
            # what must be rested on: a proof that goes round it keeps every ban, and is refused for that
            got = self.ask(td, self.U, ["proved", "clean", "through"], ["twin"], require=["rival"])["entries"]
            self.assertEqual([(r["verdict"], r.get("does_not_rest_on")) for r in got], [("admitted", None), ("refused", ["rival"]), ("admitted", None)])
            self.assertEqual([s["constant"] for s in got[2]["rests_on_what_is_required"][0]["route"]], ["through", "proved", "rival"])
            got = self.ask(td, self.U, ["clean", "stated", "basis"], require=["Classical.choice"])["entries"]
            self.assertEqual([r["verdict"] for r in got], ["admitted", "unknown", "refused"])
            with self.assertRaises(I.Refused):
                self.ask(td, self.U, ["clean"], require=["nothing_has_this"])
            # a ban nothing answers to would admit everything
            for bad in (["nothing_has_this"], ["Nowhere.*"]):
                with self.assertRaises(I.Refused):
                    self.ask(td, self.U, ["clean"], bad)

    def test_a_file_compiled_now_over_an_edition(self):
        with tempfile.TemporaryDirectory() as td:
            td = pathlib.Path(td)
            whole = I.Incidence(of=I.records(write(td / "w" / "dump", *small(self.U))))
            # the edition holds A and an older B; the file's closure is B alone, and names A's constants from outside itself
            old = {**self.U, "research:B": (["research:A"], [("clean", "theorem", ["rival"], [], None)])}
            under = I.Incidence(of=I.records(write(td / "u" / "dump", *small(old))))
            top = I.Incidence(of=I.records(write(td / "t" / "dump", *small({"research:B": self.U["research:B"]}))))
            self.assertIn("rival", [t for rs in top.refs for ts in rs.values() for t in ts])
            both = I.over(top, under)
            names = [n for n, *_ in self.U["research:B"][1]]
            for bans, permit in (([("rival", ["rival"])], []), ([("all", ["rival", "basis"])], []), ([], ["basis"])):
                want = P.audit(whole, names, bans, permit, [])["entries"]
                got = P.audit(both, names, bans, permit, [])["entries"]
                self.assertEqual(len(got), len(names))                      # the file's own, not the edition's of the same name
                self.assertEqual([(r["entry"], r["verdict"], r["rests_on"], r.get("refused_by")) for r in got],
                                 [(r["entry"], r["verdict"], r["rests_on"], r.get("refused_by")) for r in want])
            self.assertEqual(P.audit(both, ["clean"], [("rival", ["rival"])], [], [])["entries"][0]["verdict"], "admitted")
            # another foundation beneath: nothing refuses it, and it is not admitted
            under.about["foundation"] = "another"
            r = P.audit(I.over(top, under), ["clean", "proved"], [("rival", ["rival"])], [], [])["entries"]
            self.assertEqual([x["verdict"] for x in r], ["unknown", "refused"])

    def test_one_foundation_build_under_its_two_names(self):
        """The edition's dump names the build by content and its EDITION.json adds the server's name: a file compiled on
        the build of that name is read over it, and one compiled on any other is not."""
        with tempfile.TemporaryDirectory() as td:
            td = pathlib.Path(td)
            top = I.Incidence(of=I.records(write(td / "t" / "dump", *small({"research:B": self.U["research:B"]}))))
            with contextlib.redirect_stdout(io.StringIO()):
                I.build(write(td / "dump", *small(self.U)), td / "edition" / "incidence")
            by_content = I.Incidence(td / "edition" / "incidence").about["foundation"]
            for doc, name, verdict in (({"foundation": by_content, "foundation_build": "1.1.0-aa"}, "1.1.0-aa", "admitted"),
                                       ({"foundation": by_content, "foundation_build": "1.1.0-aa"}, "1.1.0-bb", "unknown"),
                                       ({"foundation": "portable-other", "foundation_build": "1.1.0-aa"}, "1.1.0-aa", "unknown"),
                                       (None, "1.1.0-aa", "unknown"), (None, by_content, "admitted")):
                (td / "edition" / "EDITION.json").unlink(missing_ok=True)
                if doc:
                    (td / "edition" / "EDITION.json").write_text(json.dumps(doc))
                top.about["foundation"] = name
                r = P.audit(I.over(top, P.under(td / "edition" / "incidence", name)), ["clean"], [("rival", ["rival"])], [], [])["entries"][0]
                self.assertEqual(r["verdict"], verdict, (doc, name))

    def test_against_enumeration(self):
        met = collections.Counter()
        with tempfile.TemporaryDirectory() as td:
            for seed in range(40):
                rng = random.Random(seed)
                dump = write(pathlib.Path(td) / str(seed) / "dump", *fabricate(seed))
                inc = I.Incidence(of=I.records(dump))
                n = len(inc.name)
                step = [{t for role in P.KERNEL for t in inc.refs[i].get(role, ())} for i in range(n)]
                tops = [i for i in range(n) if inc.top[i]]
                for _ in range(6):
                    v, b = rng.choice(tops), rng.choice(tops)
                    if inc.name[v] == inc.name[b] or len(inc.at[inc.name[v]]) > 1:
                        continue
                    reach, layer, dist, level = {v}, {v}, {v: 0}, 0        # by sets, a level at a time
                    while layer:
                        layer, level = {t for i in layer for t in step[i] if isinstance(t, int)} - reach, level + 1
                        dist.update(dict.fromkeys(layer, level))
                        reach |= layer
                    banned = {i for i in reach - {v} if inc.written(i) is not None and inc.name[inc.written(i)] == inc.name[b] or inc.name[i] == inc.name[b]}
                    unread = any(t == inc.name[b] for i in reach for t in step[i])      # the name, where the unit does not see the constant
                    r = P.audit(inc, [inc.name[v]], [(inc.name[b], [inc.name[b]])], [], [])["entries"][0]
                    self.assertEqual(r["verdict"] == "refused", bool(banned) or unread, (seed, inc.name[v], inc.name[b]))
                    self.assertEqual(r["rests_on"]["constants"], len(reach) - 1)
                    self.assertEqual(r["rests_on"]["outside_the_population"], len({t for i in reach for t in step[i] if isinstance(t, str)}))
                    met["refused" if banned else "by the name alone" if unread else "admitted"] += 1
                    if not banned and unread:
                        self.assertTrue(r["refused_by"][0]["route"][-1]["outside_the_population"])
                    if banned:
                        route = r["refused_by"][0]["route"]
                        ids = [v]
                        for s in route[1:]:                                # each step is named where the route says, by the one before
                            nxt = [t for t in inc.refs[ids[-1]].get(s["named_in_the"], ()) if isinstance(t, int) and inc.name[t] == s["constant"]]
                            self.assertTrue(nxt, (seed, route))
                            ids.append(nxt[0])
                        self.assertIn(ids[-1], banned)
                        self.assertEqual(len(route) - 1, min(dist[i] for i in banned), (seed, route))
                        met["longer than one step"] += len(route) > 2
        self.assertTrue(all(met[k] for k in ("refused", "admitted", "by the name alone", "longer than one step")), met)


if __name__ == "__main__":
    unittest.main()
