#!/usr/bin/env python3
"""incidence.py on fabricated dumps: its projection against the rule read straight off the dump's rows, a build that
reads only what changed against a build from nothing, and what it keeps that the projection drops.

    python3 CascadeMemory/consolidation/tests/incidence_test.py           (no Lean)
"""
import collections
import contextlib
import io
import json
import pathlib
import random
import shutil
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
import dependencies as D  # noqa: E402
import incidence as I  # noqa: E402

KINDS = ("theorem", "theorem", "definition", "definition", "abbrev", "instance", "structure", "inductive", "opaque")
OUTSIDE = ("Nat", "Eq", "Mathlib.Order.le_trans", "List.map")


def fabricate(seed, units=6):
    """{unit id: row of INDEX.json}, {unit id: dump rows}: units that import earlier ones, written declarations with the
    parts Lean makes for them here and in a later unit, rows in an older form, one name in two units, and references to
    what a unit imports, to what it does not, and to what no unit holds."""
    rng = random.Random(seed)
    index, rows, declared = {}, {}, {}
    ids = [f"{'foundation' if k < 2 else 'research'}:U{k}" for k in range(units)]
    for k, u in enumerate(ids):
        imports = sorted(rng.sample(ids[:k], rng.randint(0, min(k, 2)))) if k else []
        sees = set()
        work = list(imports)
        while work:
            x = work.pop()
            if x not in sees:
                sees.add(x)
                work += index[x]["imports"]
        known = [n for x in ids[:k] for n in declared[x]]                  # also what it does not import
        visible = [n for x in sorted(sees) for n in declared[x]]
        mine, out, line = [], [], 1

        def part(pool):
            cs = rng.sample(pool, min(len(pool), rng.randint(0, 4))) if pool else []
            cs += rng.sample(OUTSIDE, rng.randint(0, 2))
            p = {"d": f"s{rng.randint(0, 9)}", "c": cs, "n": len(cs)}
            if pool and rng.random() < .2:
                p["nl"] = [rng.choice(pool)]
            if pool and rng.random() < .1:
                p["sl"] = [rng.choice(pool)]
            if rng.random() < .15:
                p["ns"] = [f"Cascade.Space{rng.randint(0, 3)}"]
            return p
        for j in range(rng.randint(3, 7)):
            name = f"Cascade.U{k}.d{j}" if rng.random() > .08 or not known else rng.choice(known)     # a name another unit has
            if name in mine:
                continue
            kind = rng.choice(KINDS)
            pool = mine + visible + (known if rng.random() < .3 else [])
            d = {"name": name, "kind": kind, "module": f"M.U{k}", "type": part(pool), "own": {"kind": "authored"},
                 "range": [line, line + 3, 0, 0, 0]}
            if kind != "opaque":
                d["value"] = part(pool)
            line += 5
            out.append(d)
            if kind in ("structure", "inductive"):
                d["ctors"] = [{"label": "mk", "d": "c", "c": part(pool)["c"]}]
                d.pop("value", None)
                out.append({"name": name + ".mk", "kind": "constructor", "module": f"M.U{k}", "type": part(pool), "induct": name, "cidx": 0,
                            "own": {"kind": "generated", "parent": name}})
                out.append({"name": name + ".rec", "kind": "recursor", "module": f"M.U{k}", "type": part(pool),
                            "own": {"kind": "generated", "parent": name}})
            if rng.random() < .5:                                                             # a part Lean generated for it here
                out.append({"name": name + ".match_1", "kind": "definition", "module": f"M.U{k}", "type": part(pool), "value": part(pool),
                            "own": {"kind": "generated", "parent": name}})
            if rng.random() < .25:                                                            # a part of a part
                out.append({"name": name + ".match_1.eq_1", "kind": "theorem", "module": f"M.U{k}", "type": part(pool), "value": part(pool),
                            "own": {"kind": "generated", "parent": name + ".match_1"}})
            if rng.random() < .2:                                                             # written inside its range
                out.append({"name": name + ".inner", "kind": "definition", "module": f"M.U{k}", "type": part(pool), "value": part(pool),
                            "own": {"kind": "authored"}, "range": [line - 4, line - 3, 0, 2, 9]})
            if rng.random() < .15:                                                            # an older dump's row
                out.append({"name": name + ".aux", "kind": "theorem", "module": f"M.U{k}", "type": part(pool), "value": part(pool),
                            "auxiliary": True, "parent": name, **({"range": [line + 40, line + 41, 0, 0, 0]} if rng.random() < .5 else {})})
            if rng.random() < .1:
                out.append({"name": name + ".amb", "kind": "theorem", "module": f"M.U{k}", "type": part(pool), "value": part(pool),
                            "own": {"kind": "ambiguous", "parent": name}})
            mine.append(name)
        for name in rng.sample(visible, min(len(visible), 2)):                                 # realized where it is first unfolded
            out.append({"name": name + f".eq_{k}", "kind": "theorem", "module": f"M.U{k}", "type": part(mine + visible), "value": part(mine + visible),
                        "own": {"kind": "generated", "parent": name}})
        if rng.random() < .3:
            out.append({"name": f"Cascade.U{k}.orphan", "kind": "theorem", "module": f"M.U{k}", "type": part(mine), "value": part(mine),
                        "own": {"kind": "generated", "parent": "Nowhere.at_all"}})
        declared[u] = mine
        index[u] = {"file": f"F/U{k}.lean", "tier": u.split(":")[0], "module": f"M.U{k}", "state": "ok", "imports": imports, "dump": f"U{k}.jsonl"}
        rows[u] = out
    return index, rows


def write(d, index, rows):
    d.mkdir(parents=True, exist_ok=True)
    for u, r in index.items():
        if r["state"] == "ok":
            (d / r["dump"]).write_text("".join(json.dumps(x) + "\n" for x in rows[u]))
    (d / "INDEX.json").write_text(json.dumps({"schema": "CASCADE-CONSOLIDATION-DUMP-1", "foundation": "F", "units": index}))
    return d


def tree_of(d):
    return {p.relative_to(d).as_posix(): p.read_bytes() for p in sorted(d.rglob("*")) if p.is_file()}


def by_the_rule(dump):
    """The graph of a dump read straight off its rows with families.py's rule of what belongs to what: (names, {from: {to:
    bits}}, outside counts, parts without an owner).  Written a second time here, and only here, to hold the projection to."""
    import families
    an = families.Analysis(dump)
    pop, rows = an.pop, an.pop.decls
    tops = [d["i"] for d in rows if an.top(d)]
    index = {i: k for k, i in enumerate(tops)}
    out, outside, unowned = [{} for _ in tops], [set() for _ in tops], {}

    def written(j):
        seen = set()
        while j is not None and j not in seen:
            seen.add(j)
            j = an.root[j]
            if j in index:
                return index[j]
            p = an.owner(rows[j])
            j = pop.resolve(p, rows[j]["unit"]) if p else None
        return None
    for d in rows:
        me = written(d["i"])
        if me is None:
            unowned[pop.tier[d["unit"]]] = unowned.get(pop.tier[d["unit"]], 0) + 1
            continue
        own, kind = tops[me] == d["i"], rows[tops[me]]["kind"]
        value = "proof" if kind == "theorem" else "body"
        parts = [("statement", d["type"]["c"])] + [("statement", c.get("c", ())) for c in d.get("ctors") or ()] + [(value, (d.get("value") or {}).get("c", ()))]
        if not own and d["kind"] not in ("constructor", "recursor"):
            parts = [(value if kind not in ("structure", "inductive") else "statement", c) for _, c in parts]
        for layer, consts in parts:
            for c in consts:
                j = pop.resolve(c, d["unit"])
                if j is None:
                    outside[me].add(c)
                    continue
                j = written(j)
                if j is not None and j != me:
                    out[me][j] = out[me].get(j, 0) | D.BIT[layer] * (1 if own else D.VIA)
    for es in out:
        for j, b in es.items():
            es[j] = b & ~((b & 7) * D.VIA)
    return [rows[i]["name"] for i in tops], out, [len(x) for x in outside], unowned


class Projection(unittest.TestCase):
    def test_the_projection_is_the_rule_read_off_the_rows(self):
        met = dict.fromkeys(("edges", "through generated parts only", "parts without an owner", "an owner in another unit",
                             "a name in two units", "a row an older dump calls generated and somebody wrote"), 0)
        with tempfile.TemporaryDirectory() as td:
            for seed in range(40):
                root = pathlib.Path(td) / str(seed)
                dump = write(root / "dump", *fabricate(seed))
                want = by_the_rule(dump)
                I.build(dump, root / "inc", log=lambda *_: None)
                self.assertEqual(I.check(root / "inc"), [])
                inc = I.Incidence(root / "inc")
                tops, out, outside, unowned = I.project(inc)
                self.assertEqual(([inc.name[i] for i in tops], out, outside, unowned), want, seed)
                g = D.read_dump(dump)               # which is that projection, of the dump read without writing it
                self.assertEqual((g.names, g.out, [r["outside"] for r in g.rows], g.about["generated_parts_without_an_owner"]), want, seed)
                self.assertEqual([(r["file"], r["tier"]) for r in g.rows], [(inc.said(i)["file"], inc.said(i)["tier"]) for i in tops], seed)
                met["edges"] += sum(map(len, out))
                met["through generated parts only"] += sum(1 for es in out for b in es.values() if not b & 7)
                met["parts without an owner"] += sum(unowned.values())
                met["an owner in another unit"] += sum(1 for i in range(len(inc.name)) if inc.written(i) is not None and inc.unit[inc.written(i)] != inc.unit[i])
                met["a name in two units"] += sum(1 for ids in inc.at.values() if len(ids) > 1)
                met["a row an older dump calls generated and somebody wrote"] += sum(1 for i in tops if inc.name[i].endswith(".aux"))
        self.assertTrue(all(met.values()), met)             # the fabricated dumps hold each case the reading has a rule for

    def test_what_the_projection_drops_is_kept(self):
        with tempfile.TemporaryDirectory() as td:
            index = {"research:A": {"file": "A.lean", "tier": "research", "module": "A", "state": "ok", "imports": [], "dump": "A.jsonl"},
                     "research:B": {"file": "B.lean", "tier": "research", "module": "B", "state": "ok", "imports": ["research:A"], "dump": "B.jsonl"},
                     "research:C": {"file": "C.lean", "tier": "research", "module": "C", "state": "failed"}}
            t = lambda *c, **more: {"d": "s", "c": list(c), **more}
            rows = {"research:A": [{"name": "A.f", "kind": "definition", "type": t("Nat"), "value": t("Nat.succ"), "own": {"kind": "authored"}}],
                    "research:B": [{"name": "B.g", "kind": "theorem", "type": t("A.f", ns=["A"]), "value": t("Eq.refl", nl=["A.f"]), "own": {"kind": "authored"}},
                                   {"name": "A.f.eq_1", "kind": "theorem", "type": t("A.f", "Eq"), "value": t("Nat.succ", "B.g"), "own": {"kind": "generated", "parent": "A.f"}}]}
            root = pathlib.Path(td)
            I.build(write(root / "dump", index, rows), root / "inc", log=lambda *_: None)
            inc = I.Incidence(root / "inc")
            self.assertEqual((inc.about["complete"], list(inc.about["units_left_out"])), (False, ["research:C"]))
            f, g, eq = (inc.at[n][0] for n in ("A.f", "B.g", "A.f.eq_1"))
            self.assertEqual(inc.refs[g], {"type": [f], "value": ["Eq.refl"], "value_literals": [f]})
            self.assertEqual(inc.spaces[g], ["A"])
            self.assertEqual((inc.written(eq), inc.root[eq], inc.top[eq]), (f, eq, False), "its owner stands in another unit")
            self.assertEqual(inc.refs[eq], {"type": [f, "Eq"], "value": ["Nat.succ", g]})
            tops, out, outside, unowned = I.project(inc)
            self.assertEqual((out, unowned), ([{1: 16}, {0: 1}], {}), "what the part realized elsewhere names is its owner's, through a generated part")
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                I.main(["show", "f.eq_1", "--dir", str(root / "inc")])
            got = json.loads(buf.getvalue())
            self.assertEqual((got["complete"], got["constants"][0]["belongs_to"], got["constants"][0]["names"]["value"]["outside"],
                              got["constants"][0]["names"]["value"]["in_the_population"]), (False, "A.f", ["Nat.succ"], ["B.g"]))
            with contextlib.redirect_stdout(buf):
                I.main(["show", "A.f", "--dir", str(root / "inc")])
            self.assertEqual(json.loads(buf.getvalue().split("}\n{", 1)[1].join(["{", ""]))["constants"][0]["named_by"]["value_literals"]["constants"], ["B.g"])
            with self.assertRaises(SystemExit) as e:
                I.main(["show", "No.such", "--dir", str(root / "inc")])
            self.assertIn('"found": false', str(e.exception))


class Incremental(unittest.TestCase):
    def test_a_build_that_reads_what_changed_writes_what_a_build_from_nothing_writes(self):
        with tempfile.TemporaryDirectory() as td:
            for seed in range(12):
                root = pathlib.Path(td) / str(seed)
                index, rows = fabricate(seed)
                dump = write(root / "dump", index, rows)
                first = I.build(dump, root / "a", root / "kept", log=lambda *_: None)
                self.assertEqual((first["read_anew"], first["kept"]), (len(index), 0))
                again = I.build(dump, root / "a2", root / "kept", log=lambda *_: None)
                self.assertEqual((again["read_anew"], tree_of(root / "a2")), (0, tree_of(root / "a")))
                # one unit gains a declaration: it and the units that import it are read again, and no other
                rng = random.Random(seed)
                u = rng.choice(sorted(index))
                rows[u].append({"name": u.split(":")[1] + ".added", "kind": "theorem", "type": {"d": "s", "c": [rows[u][0]["name"], "Nat"]},
                                "value": {"d": "s", "c": []}, "own": {"kind": "authored"}})
                write(dump, index, rows)
                closure = I.closures(index, sorted(index))
                touched = [x for x in index if u in closure[x]]
                later = I.build(dump, root / "b", root / "kept", log=lambda *_: None)
                self.assertEqual(later["read_anew"], len(touched), seed)
                I.build(dump, root / "clean", log=lambda *_: None)
                self.assertEqual(tree_of(root / "b"), tree_of(root / "clean"), seed)
                self.assertNotEqual(tree_of(root / "b"), tree_of(root / "a"))
                self.assertEqual(len(list((root / "kept").glob("*.json"))), len(index), "one generation is kept")
                # a kept file that is not whole is not believed: its unit is read, and the reading is the same
                cut = sorted((root / "kept").glob("*.json"))[0]
                cut.write_bytes(cut.read_bytes()[:-7])
                mended = I.build(dump, root / "c", root / "kept", log=lambda *_: None)
                self.assertEqual((mended["read_anew"], tree_of(root / "c")), (1, tree_of(root / "clean")), seed)
                self.assertEqual(sorted(x.name for x in (root / "kept").iterdir() if x.suffix != ".json"), [])
                D.read_dump(dump)                   # dependencies.py keeps the units beside the dump: with them and without, one reading
                self.assertEqual(len(list((root / "incidence" / "kept").glob("*.json"))), len(index))
                g = D.read_dump(dump)
                shutil.rmtree(root / "incidence")
                h = D.read_dump(dump)
                self.assertEqual((g.names, g.out, g.rows), (h.names, h.out, h.rows), seed)

    def test_a_changed_file_is_refused(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            I.build(write(root / "dump", *fabricate(1)), root / "inc", log=lambda *_: None)
            p = root / "inc/u/0.json"
            p.write_text(p.read_text().replace("Cascade.U0", "Cascade.V0", 1))
            self.assertTrue(I.check(root / "inc"))
            with self.assertRaises(SystemExit) as e:
                I.Incidence(root / "inc")
            self.assertIn("is not the file the edition wrote", str(e.exception))
            with self.assertRaises(SystemExit) as e:
                I.Incidence(root / "none")
            self.assertIn("holds no incidence", str(e.exception))


def small(units, left=()):
    """A dump of {unit: (imports, [row])}; a row is (name, kind, what its type names, what its value names, generated for)."""
    index, rows = {}, {}
    for u, (imports, decls) in units.items():
        index[u] = {"file": u.split(":")[1] + ".lean", "tier": u.split(":")[0], "module": u.split(":")[1], "imports": list(imports),
                    "state": "failed" if u in left else "ok", "dump": u.split(":")[1] + ".jsonl"}
        rows[u] = [{"name": n, "kind": k, "type": {"d": "t" + n, "c": list(t), **({"nl": list(lit)} if lit else {})},
                    "value": {"d": "v" + n, "c": list(v)}, "own": {"kind": "generated", "parent": par} if par else {"kind": "authored"}}
                   for n, k, t, v, par, *lit in decls]
    return index, rows


class Audit(unittest.TestCase):
    def ask(self, td, units, entries, bans=(), permit=(), outside=(), digests=None, copies=False, left=(), require=()):
        dump = write(pathlib.Path(td) / str(len(list(pathlib.Path(td).iterdir()))) / "dump", *small(units, left))
        inc = I.Incidence(of=I.records(dump))
        return I.audit(inc, entries, [(str(b), b if isinstance(b, list) else [b]) for b in bans], list(permit), list(outside), digests, copies, require=require)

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
            dig = {"rival": "d1", "twin": "d1", "basis": "d2"}
            one = self.ask(td, self.U, ["copy"], ["rival"], digests=dig)
            self.assertEqual(one["entries"][0]["verdict"], "admitted")
            self.assertEqual(one["entries"][0]["rests_on_the_content_of_something_banned_under_another_name"], [{"constant": "twin", "has_the_content_of": "rival"}])
            two = self.ask(td, self.U, ["copy"], ["rival"], digests=dig, copies=True)["entries"][0]
            self.assertEqual((two["verdict"], two["refused_by"][0]["route"][-1]["has_the_content_of"]), ("refused", "rival"))
            self.assertTrue(any("another name" in x for x in self.ask(td, self.U, ["copy"], ["rival"])["not_checked"]))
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
                want = I.audit(whole, names, bans, permit, [])["entries"]
                got = I.audit(both, names, bans, permit, [])["entries"]
                self.assertEqual(len(got), len(names))                      # the file's own, not the edition's of the same name
                self.assertEqual([(r["entry"], r["verdict"], r["rests_on"], r.get("refused_by")) for r in got],
                                 [(r["entry"], r["verdict"], r["rests_on"], r.get("refused_by")) for r in want])
            self.assertEqual(I.audit(both, ["clean"], [("rival", ["rival"])], [], [])["entries"][0]["verdict"], "admitted")
            # another foundation beneath: nothing refuses it, and it is not admitted
            under.about["foundation"] = "another"
            r = I.audit(I.over(top, under), ["clean", "proved"], [("rival", ["rival"])], [], [])["entries"]
            self.assertEqual([x["verdict"] for x in r], ["unknown", "refused"])

    def test_against_enumeration(self):
        met = collections.Counter()
        with tempfile.TemporaryDirectory() as td:
            for seed in range(40):
                rng = random.Random(seed)
                dump = write(pathlib.Path(td) / str(seed) / "dump", *fabricate(seed))
                inc = I.Incidence(of=I.records(dump))
                n = len(inc.name)
                step = [{t for role in I.KERNEL for t in inc.refs[i].get(role, ())} for i in range(n)]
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
                    r = I.audit(inc, [inc.name[v]], [(inc.name[b], [inc.name[b]])], [], [])["entries"][0]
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
