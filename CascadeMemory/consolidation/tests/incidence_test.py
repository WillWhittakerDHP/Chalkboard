#!/usr/bin/env python3
"""incidence.py on fabricated dumps: its projection against the rule read straight off the dump's rows, a build that
reads only what changed against a build from nothing, and what it keeps that the projection drops.

    python3 CascadeMemory/consolidation/tests/incidence_test.py           (no Lean)
"""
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

    def test_a_unit_whose_reading_fails_or_comes_back_under_the_same_keys(self):
        # the dump keys a unit from what was compiled, before it reads it: the keys here do not move with the reading
        units = {"research:Base": ((), [("seed", "definition", [], [], None)]),
                 "research:User": (["research:Base"], [("useSeed", "theorem", ["seed"], ["seed"], None)]),
                 "research:Else": ((), [("other", "definition", [], [], None)])}

        def dump_at(root, left):
            index, rows = small(units, left)
            for u, r in index.items():
                r["key"] = "compiled-" + u
            for u in left:                          # its rows were written by an earlier reading and are still there
                (root / "dump").mkdir(parents=True, exist_ok=True)
                (root / "dump" / index[u]["dump"]).write_text("".join(json.dumps(x) + "\n" for x in rows[u]))
            return write(root / "dump", index, rows)

        def edges(d):
            inc = I.Incidence(d)
            return sorted((inc.name[i], role, t if isinstance(t, str) else inc.name[t]) for i, rs in enumerate(inc.refs) for role, ts in rs.items() for t in ts)
        for order in (["research:Base"], []), ([], ["research:Base"]), (["research:Base"], [], ["research:Base"], []):
            with tempfile.TemporaryDirectory() as td:
                root = pathlib.Path(td)
                for n, left in enumerate(order):
                    dump = dump_at(root, left)
                    warm = I.build(dump, root / f"warm{n}", root / "kept", log=lambda *_: None)
                    I.build(dump, root / f"clean{n}", log=lambda *_: None)
                    self.assertEqual(tree_of(root / f"warm{n}"), tree_of(root / f"clean{n}"), (order, n))
                    self.assertEqual(I.check(root / f"warm{n}"), [])
                    inc = I.Incidence(root / f"warm{n}")
                    self.assertEqual(inc.about["complete"], not left)
                    self.assertEqual(("useSeed", "type", "seed") in edges(root / f"warm{n}"), True)
                    self.assertEqual(isinstance(inc.refs[inc.at["useSeed"][0]]["type"][0], int), not left, (order, n))
                    if n:                           # the unit that imports it is read again; the one that does not is kept
                        self.assertEqual(warm["read_anew"], 1 + (not left), (order, n))

    def test_a_kept_file_under_a_key_that_is_not_its_own_is_read_again(self):
        with tempfile.TemporaryDirectory() as td:
            root = pathlib.Path(td)
            index, rows = fabricate(3)
            dump = write(root / "dump", index, rows)
            I.build(dump, root / "a", root / "kept", log=lambda *_: None)
            u = sorted(index)[-1]
            rows[u].append({"name": u.split(":")[1] + ".added", "kind": "theorem", "type": {"d": "s", "c": ["Nat"]}, "value": {"d": "s", "c": []}, "own": {"kind": "authored"}})
            write(dump, index, rows)
            stale = {json.loads(p.read_bytes())["record"]["unit"]: p for p in (root / "kept").glob("*.json")}[u]
            closure = I.closures(index, sorted(index))
            made = {n: I.tree.file_sha(I.HERE / n) for n in I.READ_BY}
            now = I.unit_key(dump, index, u, closure, made)
            self.assertNotEqual(stale.stem, now)
            shutil.copy(stale, root / "kept" / f"{now}.json")       # the stale record, whole and valid, under the name now expected
            got = I.build(dump, root / "b", root / "kept", log=lambda *_: None)
            I.build(dump, root / "clean", log=lambda *_: None)
            self.assertEqual((got["read_anew"], tree_of(root / "b")), (1, tree_of(root / "clean")))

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
            # the manifest says what is complete: one from another build is not taken on its word
            index, rows = fabricate(2)
            left = sorted(index)[-1]
            whole = I.build(write(root / "w" / "dump", index, rows), root / "whole", log=lambda *_: None)
            index[left]["state"] = "failed"
            I.build(write(root / "p" / "dump", index, rows), root / "part", log=lambda *_: None)
            self.assertFalse(I.Incidence(root / "part").about["complete"])
            shutil.copy(root / "whole" / "manifest.json", root / "part" / "manifest.json")
            self.assertTrue(I.check(root / "part"))
            with self.assertRaises(SystemExit) as e:
                I.Incidence(root / "part")
            self.assertIn("manifest.json is not the file the edition wrote", str(e.exception))


if __name__ == "__main__":
    unittest.main()
