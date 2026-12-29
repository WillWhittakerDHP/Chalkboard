#!/usr/bin/env python3
"""One compiled constant against a whole policy, on everything it rests on.

    policy.py ENTRY … [--ban NAME | '{"all": […]}'] [--permit NAME] [--outside NAME] [--require NAME] [--policy FILE]
              [--copies] [--facts FILE] [--dir DIR | --dump DIR] [--file FILE.lean …]

The answer for each entry is `admitted`, `refused` with the route, or `unknown` with what was not read.  It is a reading of
the incidence (incidence.py), where nothing is folded: an entry rests on the constants its type, its value and its
constructors name, and on what those rest on, generated parts as Lean made them.  That is what Lean checked, so a
statement that names a banned definition is refused by its type however harmless its proof.

--dir: an edition's incidence (default: the served one).  --dump: a dump of this checkout.  --file: the entry stands in a
file of this checkout that no edition holds; the file is compiled now with what it imports, as `existing.py file` does it,
and read over the edition, so what a new witness rests on in the foundation is followed there.

`dependencies.py respond` asks the other question, what a whole population answers to bans, on the folded graph.  The
Lab's `lean_check must_not_use` asks Lean itself the single-ban question of a whole file, through Mathlib to Lean's core;
the two follow the same relation and must agree where both answer."""
import argparse
import collections
import hashlib
import json
import pathlib
import shutil
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402
from incidence import EDITION, SCHEMA, Incidence, Refused, over, records  # noqa: E402

KERNEL = ("type", "value", "constructors")              # the roles a checked constant depends on; a name literal is not one
POLICY = ('a policy: --ban NAME (one declaration with everything generated for it; `Prefix.*` for all under a namespace), --ban \'{"all": '
          '[NAME, …]}\' (resting on all of them together), --permit NAME | Prefix.* (then nothing else of the population may be rested on), '
          '--outside NAME | Prefix.* (then no other constant of Mathlib or Lean may be), --require NAME (it must rest on this), or '
          '--policy FILE with {"ban": […], "permit": […], "outside": […], "require": […]}')


class Names:
    """A set of names given as exact names and `Prefix.*`: the declaration `Prefix`, if there is one, and all under it,
    as `lean_check must_not_use` reads a name."""

    def __init__(self, given):
        self.given = list(given)
        self.exact = {n[:-2] if n.endswith(".*") else n for n in self.given}
        self.under = tuple(n[:-1] for n in self.given if n.endswith(".*"))

    def __contains__(self, name):
        return name in self.exact or bool(self.under) and name.startswith(self.under)


def read_policy(a):
    doc = {"ban": [], "permit": [], "outside": [], "require": []}
    if a.policy:
        got = json.loads(pathlib.Path(a.policy).read_text(encoding="utf-8"))
        if not isinstance(got, dict) or set(got) - set(doc) or not all(isinstance(v, list) for v in got.values()):
            raise Refused(POLICY)
        doc.update(got)
    doc["ban"] += [json.loads(b) if b.lstrip().startswith("{") else b for b in a.ban or ()]
    doc["permit"] += a.permit or []
    doc["outside"] += a.outside or []
    doc["require"] += a.require or []
    bans = []
    for b in doc["ban"]:
        if isinstance(b, str) and b:
            bans.append((b, [b]))
        elif isinstance(b, dict) and set(b) == {"all"} and isinstance(b["all"], list) and len(b["all"]) > 1 and all(isinstance(n, str) and n for n in b["all"]):
            bans.append(("all: " + ", ".join(b["all"]), b["all"]))
        else:
            raise Refused(POLICY)               # a ban that is not read is not passed over
    if (not all(isinstance(n, str) and n for n in doc["permit"] + doc["outside"] + doc["require"])
            or not (bans or doc["permit"] or doc["outside"] or doc["require"])):
        raise Refused(POLICY)
    return {"bans": bans, "permit": doc["permit"], "outside": doc["outside"], "require": doc["require"]}


def audit(inc, entries, bans, permit=(), outside=(), digests=None, copies=False, show=12, apart=(), require=()):
    """Each entry against the whole policy, on what its checked constant depends on: the constants its type, value and
    constructors name, and theirs, generated parts as they are and nothing folded.  `digests`: {(written name, module):
    content}; a name alone stands for the one constant of the population that has it, and for none where two have."""
    name, owned = inc.name, {}
    incomplete = bool(inc.about["why_incomplete"])

    def owner(i):                               # the written declaration's name where it has one: a ban on f bars f.match_1
        if i not in owned:
            w = inc.written(i)
            owned[i] = name[i] if w is None else name[w]
        return owned[i]
    abroad_all = {t for rs in inc.refs for role, ts in rs.items() if role in KERNEL for t in ts if isinstance(t, str)}

    def content_of(w):
        """The content of written declaration `w`, the one in its own unit: two units may each have a constant of one name."""
        if not digests or w is None:
            return None
        d = digests.get((name[w], inc.docs[inc.unit[w]]["module"]))
        return digests.get(name[w]) if d is None and len(inc.at.get(name[w], ())) == 1 else d
    tops = [i for i in range(len(name)) if inc.top[i]]
    holders = collections.defaultdict(set)      # content -> the written declarations that have it
    for w in tops if digests else ():
        if content_of(w):
            holders[content_of(w)].add(w)
    members, alike, beyond, blind = [], {}, [], []

    def named(n, what):
        """The names `n` stands for, which something must have."""
        m = Names([n])
        if any(x in m for x in abroad_all):
            beyond.append(n)                    # it names a constant whose own references nothing here holds
        elif not any(x in m for x in inc.at):
            short = [] if n.endswith(".*") else sorted({x for x in inc.at if x.endswith("." + n)})
            if len(short) != 1:                 # a ban on a name nothing has would admit everything, and say it had checked
                raise Refused(json.dumps({"schema": SCHEMA, what: n, "found": False,
                                          "why": f"{len(short)} constants of the population end in it" if short else
                                                 "no constant has this name or stands under it, in the population or among those it names outside",
                                          "they": short[:20]}))
            m = Names([short[0]])
        return m
    needed = [(n, (named(n, "require"), set())) for n in require]
    far = set(beyond)                           # a requirement outside is met only where it is named; a ban outside is the open question
    del beyond[:]
    for label, names in bans:
        sets = []
        for n in names:
            m = named(n, "ban")
            same = set()                        # what has a banned declaration's content under a name the ban does not bar
            for b in (w for w in tops if digests and name[w] in m):
                if content_of(b) is None:
                    blind.append(name[b])       # banned, and what its content is was not given: its copies are not seen
                for x in holders.get(content_of(b), ()):
                    if name[x] not in m:
                        same.add(x)
                        alike.setdefault(x, name[b])
            sets.append((m, same if copies else set()))
        members.append(sets)
    allowed, abroad = Names(permit) if permit else None, Names(outside) if outside else None
    out = []
    for e in entries:
        hits = inc.at.get(e) or [i for n, ids in inc.at.items() if n.endswith("." + e) for i in ids]
        if len({name[i] for i in hits}) != 1:
            raise Refused(json.dumps({"schema": SCHEMA, "entry": e, "found": False,
                                      "why": f"{len({name[i] for i in hits})} constants of the population end in it" if hits else
                                             "no compiled constant of the population has this name", "they": sorted({name[i] for i in hits})[:20]}))
        for v in hits:
            pred, order, away, literal = {v: None}, [v], {}, {}
            for i in order:                     # breadth first: the route kept to each constant is a shortest one
                for role, ts in inc.refs[i].items():
                    for t in ts:
                        if role not in KERNEL:
                            literal.setdefault(t if isinstance(t, str) else owner(t), i)
                        elif isinstance(t, str):
                            away.setdefault(t, (i, role))
                        elif t not in pred:
                            pred[t] = (i, role)
                            order.append(t)

            def route(t, last=None):
                """From the entry to t, each constant with the part of the one before it that names it."""
                steps = [] if last is None else [{"constant": t, "outside_the_population": True, "named_in_the": last[1]}]
                i = last[0] if last else t
                while i is not None:
                    step = {"constant": name[i], **({"belongs_to": owner(i)} if owner(i) != name[i] else {})}
                    if pred[i]:
                        step["named_in_the"] = pred[i][1]
                    if inc.written(i) in alike and copies:
                        step["has_the_content_of"] = alike[inc.written(i)]
                    steps.append(step)
                    i = pred[i][0] if pred[i] else None
                return steps[::-1]

            def named_by(bar, i):               # a name the set has, or the content of something it bars, in this very unit
                return owner(i) in bar[0] or name[i] in bar[0] or inc.written(i) in bar[1]

            def first(bar, beneath=False):
                """The nearest constant the set names, inside or outside the population.  `beneath`: the entry itself and
                what Lean generated for it do not count, for nothing rests on itself."""
                if not beneath and named_by(bar, v):
                    return [{"constant": name[v], "is_itself_banned": True}]
                mine = inc.written(v)
                for i in order[1:]:
                    if named_by(bar, i) and not (beneath and mine is not None and inc.written(i) == mine):
                        return route(i)
                for t, last in away.items():
                    if t in bar[0]:
                        return route(t, last)
                return None
            refused = []
            for (label, names), sets in zip(bans, members):
                routes = [first(m) for m in sets]
                if all(routes):
                    refused.append({"ban": label, "by_the_entry's": sorted({r[1]["named_in_the"] if len(r) > 1 else "name" for r in routes}),
                                    **({"routes": routes} if len(routes) > 1 else {"route": routes[0]})})
            lacks, has = [], []
            for n, bar in needed:
                r = first(bar, beneath=True)
                (has if r else lacks).append({"requires": n, "route": r} if r else n)
            row = {"entry": name[v], **{k: x for k, x in inc.said(v).items() if k in ("kind", "module", "file", "line")},
                   "rests_on": {"constants": len(order) - 1, "of_them_generated": sum(1 for i in order[1:] if not inc.top[i]),
                                "written_declarations": len({inc.written(i) for i in order[1:]} - {None, v}), "outside_the_population": len(away)}}
            if allowed is not None:
                off = [i for i in order[1:] if owner(i) not in allowed and name[i] not in allowed and inc.written(i) != v]
                row["outside_the_permitted"] = {"count": len({owner(i) for i in off}), "nearest": [route(i) for i in off[:show]],
                                                **({"not_all_listed": True} if len(off) > show else {})}
            if abroad is not None:
                off = sorted(t for t in away if t not in abroad)
                row["outside_constants_not_permitted"] = {"count": len(off), "nearest": [route(t, away[t]) for t in off[:show]],
                                                          **({"not_all_listed": True} if len(off) > show else {})}
            barred = [n for sets in members for m, _ in sets for n in literal if n in m]
            if barred:                          # a name in a quotation or a list of names: no dependence, and not nothing
                row["names_something_banned_only_as_a_literal"] = sorted(set(barred))[:show]
            twins = sorted({(owner(i), alike[inc.written(i)]) for i in order[1:] if inc.written(i) in alike})
            if twins and not copies:
                row["rests_on_the_content_of_something_banned_under_another_name"] = [{"constant": x, "has_the_content_of": b} for x, b in twins[:show]]
            if has:
                row["rests_on_what_is_required"] = has
            itself = [n for n, bar in needed if named_by(bar, v)]
            if itself:
                row["is_itself_required"] = itself
            away_only = [n for n in lacks if n in far and away]
            unread = [n for n in lacks if n not in away_only and incomplete and away]      # a route through a unit not read is not seen
            lacks = [n for n in lacks if n not in away_only and n not in unread]
            if lacks:
                row["does_not_rest_on"] = lacks
            # a constant that is not of the units read is Mathlib's or Lean's, or of a unit that was not read: with units
            # left out, it is a violation only where the population's own basis would not permit it either
            off = [t for t in away if abroad is not None and t not in abroad]
            unsure = [t for t in off if incomplete and (allowed is None or t in allowed)]
            bad = bool(refused or lacks or row.get("outside_the_permitted", {}).get("count") or len(off) > len(unsure))
            if refused:
                row["refused_by"] = refused
            why = [*inc.about["why_incomplete"]]
            if unread:
                why.append(f"{', '.join(unread)}: required, and not reached in what was read; {len(away)} constants this rests on are not of "
                           "the units read, and a route through a unit that was not read is not seen")
            if unsure:
                why.append(f"{len(unsure)} constants it names are not of the units read and not permitted outside ({', '.join(sorted(unsure)[:show])}): "
                           "whether they are Mathlib's and Lean's or of a unit that was not read is not known")
            if copies and members:              # the entry's own content too: a copy of what is banned is itself barred
                dark = sorted({name[w] for w in {inc.written(i) for i in order} - {None} if content_of(w) is None})
                if blind:
                    why.append(f"{', '.join(sorted(set(blind))[:show])}: banned, and the facts given do not say what its content is: "
                               "what has that content under another name is not looked for")
                if dark:
                    why.append(f"{len(dark)} declarations, of it and what it rests on, have no content in the facts given ({', '.join(dark[:show])}): "
                               "whether one of them is a copy of something banned is not read")
            if away_only:
                why.append(f"{', '.join(away_only)}: required, outside the population and not named by anything this rests on there; whether the "
                           f"{len(away)} outside constants it rests on rest on it is not read")
            if inc.twice & away.keys():
                why.append(f"{', '.join(sorted(inc.twice & away.keys())[:show])}: two constants of the edition have the name, and neither was followed")
            if beyond and away:                 # Mathlib and Lean are named here, and not read: a route through them is not seen
                why.append(f"{', '.join(beyond)}: outside the population, where only being named by a constant of the population is seen; "
                           f"what the {len(away)} outside constants this rests on rest on themselves is not read")
            row["verdict"] = "refused" if bad else "unknown" if why else "admitted"
            if not bad and why:
                row["unknown_because"] = why
            out.append(row)
    checked = [f"{len(bans)} ban{'s' if len(bans) != 1 else ''}", *(["the permitted basis"] if permit else []), *(["outside constants"] if outside else []),
               *([f"{len(needed)} required"] if needed else [])]
    return {"schema": SCHEMA, "complete": inc.about["complete"], "why_not": inc.about["why_incomplete"], "foundation": inc.about.get("foundation"),
            "of": (inc.about.get("inputs") or {}).get("dump"),
            "policy": {"bans": [label for label, _ in bans], "permit": list(permit), "outside": list(outside), "require": list(require), "copies": bool(copies)},
            "checked": checked,
            "not_checked": [*([] if permit or needed else ["no permitted basis and nothing required was given: what is not banned is not thereby chosen"]),
                            *(["resting on what is required is naming it somewhere beneath: whether the argument goes through it is not read here"] if needed else []),
                            *([] if outside else ["no permission for constants outside the population was given: Mathlib and Lean are rested on freely"]),
                            *([] if digests else ["no content digests were read: a banned declaration under another name is not looked for"]),
                            *apart],
            "entries": out,
            "means": "an entry is one compiled constant. It rests on the constants its type, its value and its constructors name, and on what "
                     "those rest on: generated parts as Lean made them, nothing folded into the declaration they belong to, name literals apart. "
                     "A ban bars the declaration named, everything generated for it, and with `Prefix.*` all under the namespace; `all` bars "
                     "resting on every one of them together. `refused` gives a shortest route, constant by constant, each with the part of the one "
                     "before it that names it (`named_in_the`): a route that leaves by the entry's type bars the statement whatever its proof. `--require`: the entry "
                     "must rest on it, and the route by which it does is given; a proof that reaches the same statement without it keeps every "
                     "ban and is refused here. Nothing rests on itself: an entry that is what is required (`is_itself_required`) meets the "
                     "requirement only by something beneath it. `admitted` "
                     "is admitted under what `checked` lists, and `not_checked` is not covered by it. `unknown`: nothing refuses it, and "
                     "units were not read or a ban names a Mathlib or Lean constant, which other such constants may rest on unseen (a ban on a "
                     "constant of the population is decided whole: nothing outside rests on the population). A ban is on names: with --copies what has the same content under another name is barred too, "
                     "each declaration by the content it has in its own unit, and where the facts given do not say what a declaration's content is the "
                     "answer is `unknown`; a definition written out again by hand is barred by neither. Where units were not read, what cannot be "
                     "shown without them (that a required constant is not reached, that a constant is outside the population) is `unknown`, and "
                     "what is shown by what was read still refuses"}


def under(directory, build):
    """An edition's incidence, to read beneath what was compiled here on `build`.  The refresh reads a foundation build by
    its content and is told the server's name for it; a workspace on that build knows it by the server's name.  The
    edition says both, so the one build under two names is one, and any other build is another."""
    inc = Incidence(directory)
    said = pathlib.Path(directory or EDITION).parent / "EDITION.json"
    doc = tree.read_json(said) if said.is_file() else {}
    if build and build == doc.get("foundation_build") and doc.get("foundation") == inc.about.get("foundation"):
        inc.about = {**inc.about, "foundation": build}
    return inc


def contents_of(facts, about):
    """(the bytes of `facts`, a facts.jsonl; whether they are of the compilation an incidence is of; why not).  FACTS.json
    beside the file says which bytes it describes and which dump they were written from, and the incidence's manifest
    names its dump.  The bytes returned are the ones compared, so what is believed is what is read, whatever the path
    leads to afterwards.  True or False when both say; None when one of them does not.  A FACTS.json that cannot be read, or
    that describes another file, is a refusal whatever else it leaves out: only one that is absent, or silent, says nothing."""
    raw, said = facts.read_bytes(), facts.parent / "FACTS.json"
    try:
        meta = json.loads(said.read_bytes())
    except FileNotFoundError:
        meta = {}
    except (OSError, ValueError) as e:
        return raw, False, f"{said} cannot be read ({type(e).__name__}), so nothing says what {facts.name} is"
    if not isinstance(meta, dict) or not all(isinstance(meta.get(k) or {}, dict) for k in ("files", "dump")):
        return raw, False, f"{said} is not in the form facts.py writes"
    described = (meta.get("files") or {}).get(facts.name)
    if described is not None and described != hashlib.sha256(raw).hexdigest():
        return raw, False, f"{facts} is not the file that the FACTS.json beside it describes"
    theirs, ours = (meta.get("dump") or {}).get("index"), (about.get("inputs") or {}).get("index")
    if not theirs:
        return raw, None, f"nothing beside {facts} says which compilation it was written from (FACTS.json `dump`)"
    if described is None:
        return raw, False, f"{said} does not describe {facts.name}"
    if not ours:
        return raw, None, "the incidence does not say which dump it was read from"
    return raw, theirs == ours, None if theirs == ours else f"{facts} was written from another compilation than the incidence read here"


def cmd_audit(a):
    apart = []
    if a.dump and (a.dir or a.file):
        raise Refused("--dump reads a dump of this checkout by itself: --dir names an edition, and --file is read over one")
    # One place, found once: an edition's incidence, what it says of itself and its facts, or a dump and the facts beside
    # it, are then read there, whatever the name leads to meanwhile.  What stands there is taken not to change.
    a.dir = None if a.dump else pathlib.Path(a.dir or EDITION).resolve()
    a.facts = pathlib.Path(a.facts).resolve() if a.facts else None
    if a.file:
        import tempfile
        import existing
        import finder
        env, paths, foundation, project = finder.lean_setup()
        order, entries = existing.closure(a.file)
        exe, tool_key = finder.build_tool(env, foundation)
        work = tree.DATA / "inquiry"
        work.mkdir(parents=True, exist_ok=True)
        stage = pathlib.Path(tempfile.mkdtemp(prefix="audit-", dir=work))
        try:
            units, failed = existing.elaborated(order, entries, stage, env, paths, project)
            if failed:
                raise Refused(json.dumps({"schema": SCHEMA, "refused": "a file does not elaborate, so nothing of it was checked", "failed": failed},
                                         ensure_ascii=False))
            finder.read_units(units, env, exe, tool_key, {"lean": foundation["lean"], "foundation": foundation["build_id"],
                                                          "foundation_kind": foundation["kind"], "build": None, "maintained_sources": None},
                              dump=stage / "dump", jobs=1, say=lambda m: None)
            mine = Incidence(of=records(stage / "dump"))
        finally:
            shutil.rmtree(stage, ignore_errors=True)
        beneath = under(a.dir, mine.about.get("foundation"))
        inc, about, published = over(mine, beneath), beneath.about, True
        facts = a.dir.parent / "facts" / "facts.jsonl"
        apart = [f"the {len(order)} files compiled now are read as they stand in this checkout, and their declarations are not compared by "
                 "content here: `existing.py file FILE` says which of them is a copy of what"]
    elif a.dump:
        d = pathlib.Path(a.dump).resolve()
        inc = Incidence(of=records(d, d.parent / "incidence" / "kept"))
        about, published = inc.about, False     # facts beside a dump are whatever was last built there
        facts = d.parent / "facts" / "facts.jsonl"
    else:
        inc = Incidence(a.dir)
        about, published = inc.about, True
        facts = a.dir.parent / "facts" / "facts.jsonl"       # an edition's, beside its incidence
    digests = None
    if a.facts and not a.facts.is_file():
        raise Refused(f"{a.facts} is not there: --facts names the facts written from the same compilation")
    published = published and not a.facts
    facts = a.facts or (facts if facts.is_file() else None)
    if facts is not None:
        # A content says something of a constant only in the compilation it was computed in.  An edition is published
        # whole, so facts found in its directory are its own unless they say otherwise; any other facts have to say.
        raw, same, why = contents_of(facts, about)
        if same is False and published:
            raise Refused(f"the edition's facts and its incidence are of two compilations: {why}")
        if not (same or (published and same is None)):
            apart.append(f"no content was read: {why}")
            if a.copies:
                raise Refused(f"--copies needs contents from the compilation the incidence is of: {why}")
            raw = None
        if raw is not None:
            seen = collections.defaultdict(set)     # by the unit it stands in: one name can be two constants of two units
            for line in raw.split(b"\n"):          # a row ends at a line feed and nowhere else: U+2028 can stand in a string
                if not line.strip():
                    continue
                r = json.loads(line)
                if (r.get("digests") or {}).get("closure"):
                    seen[r["name"], r.get("module")].add(r["digests"]["closure"])
            digests = {k: next(iter(v)) for k, v in seen.items() if len(v) == 1}
    if a.file and digests:
        digests = {k: d for k, d in digests.items() if k[0] not in mine.at}       # the edition's digest of a name is not this checkout's
    if a.copies and not digests:
        raise Refused("--copies needs the content digests: --facts FILE, the facts written from the same compilation")
    return audit(inc, a.entry, **read_policy(a), digests=digests, copies=a.copies, show=a.show, apart=apart)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("entry", nargs="+")
    ap.add_argument("--dir")
    ap.add_argument("--dump")
    ap.add_argument("--file", action="append")
    ap.add_argument("--ban", action="append")
    ap.add_argument("--permit", action="append")
    ap.add_argument("--outside", action="append")
    ap.add_argument("--require", action="append")
    ap.add_argument("--policy")
    ap.add_argument("--facts")
    ap.add_argument("--copies", action="store_true")
    ap.add_argument("--show", type=int, default=12)
    print(json.dumps(cmd_audit(ap.parse_args(argv)), ensure_ascii=False, indent=1))
    return 0


if __name__ == "__main__":
    sys.exit(main())
