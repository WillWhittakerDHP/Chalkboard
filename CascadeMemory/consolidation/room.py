#!/usr/bin/env python3
"""A controlled population: chosen mathematics, with some of it withheld, for a reading that is independent of the rest.

    room.py make SPEC.json                  select, withhold, derive what a reader is given; writes `.work/rooms/<id>/`
    room.py check ID [--plant]              look for what was withheld in everything the reader has; --plant: does the search catch
                                            leaks put there on purpose?
    room.py open ID                         disclose the next stage
    room.py ask ID QUESTION …               put a reader's question (room_reader.py) in this workspace
    room.py pack ID --out FILE              the reader's part as one Python file that needs nothing else
    room.py build ID [-j N]                 compile the room's Lean without what is withheld, so that a reader's Lean can be tried
    room.py try ID FILE.lean [--by NAME]    elaborate a reader's file against the room and nothing else of the corpus

SPEC.json:

    {"id": "short-name",
     "include":  ["Module.Prefix", …],       the population (default: everything), and what its statements rest on
     "withhold": ["A.b", "Module.Prefix", …],
     "clients":  true,                       everything that refers to something withheld goes too, directly or not
     "copies":   true,                       so does everything with the same content, or proved equivalent to it
     "words":    ["…"],                      other words that would give it away
     "names":    "own" | "neutral",          neutral: D17, T204, … for every declaration and module, everywhere
     "instruments": ["list", "search", "show", "uses", "used-by", "landscape", "leads"],
     "stages":   [{"statements": true}, {"docs": true}, {"proof_uses": true}, {"proofs": true}]}

A stage adds to those before it: `statements` (signatures, constructors, fields), `bodies` (definitions' values and what they
use), `docs`, `proof_uses` (which declarations a proof names), `proofs` (source text), `leads`.  Names alone come first if the
first stage has none of them.  The reader's directory holds only what is open.

Order of work.  What is withheld is taken out of the population first.  Search ranking, the landscape, use counts, families and
leads are computed afterwards, from what is left, so none of them has seen it.  A lead or family that named something withheld is
dropped whole.  Two directories result: `reader/`, and `key/`, which holds the answers and is for the lead alone.

What isolation this gives.  The content of `reader/` is checked.  Who can reach what else is not this program's to decide: an
investigator with a connector, a clone of the repository or this workspace can read the whole corpus, whatever the room holds.
A reading is independent when the packed file is all its reader has: a fresh client with no repository, connector or network.
Anything else is a masked reading, and should be reported as one.  The adopted release and Mathlib are compiled into every
workspace and cannot be withheld from Lean here."""
import argparse
import base64
import collections
import gzip
import json
import pathlib
import re
import shutil
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402
import dependencies as D  # noqa: E402
import intervene as I  # noqa: E402

SCHEMA = "CASCADE-ROOM-1"
ROOMS = tree.REPO / ".work" / "rooms"
SHOWS = ("statements", "bodies", "docs", "proof_uses", "proofs", "leads")
INSTRUMENTS = ("list", "search", "show", "uses", "used-by", "landscape", "leads")
WORD = re.compile(r"[^\W\d][\w'!?₀-₉]*")


class Refused(SystemExit):
    pass


def read_spec(path):
    spec = json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    base = {"include": [], "withhold": [], "clients": True, "copies": True, "words": [], "names": "own",
            "instruments": [i for i in INSTRUMENTS if i != "leads"], "stages": [{"statements": True, "bodies": True, "docs": True, "proof_uses": True}]}
    if not isinstance(spec, dict) or set(spec) - {"id", *base} or not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,40}", str(spec.get("id"))):
        raise Refused(f"a room has an id (lower-case letters, digits, -) and only these: {sorted(base)}")
    spec = {**base, **spec}
    if spec["names"] not in ("own", "neutral") or set(spec["instruments"]) - set(INSTRUMENTS) or not spec["stages"] or \
            any(set(s) - set(SHOWS) for s in spec["stages"]):
        raise Refused(f"names: own | neutral; instruments among {list(INSTRUMENTS)}; stages of {list(SHOWS)}")
    if spec["names"] == "neutral" and any(s.get("proofs") for s in spec["stages"]):
        raise Refused("source text carries names in ways that cannot all be replaced: neutral names go without `proofs`")
    return spec


def facts_of(g):
    """The facts rows behind a graph read from an edition."""
    home = D.EDITION.resolve() if g.about["from"] == "edition" else None
    home = home or tree.DATA
    rows = {}
    with (home / "facts" / "facts.jsonl").open(encoding="utf-8") as fh:
        for x in fh:
            r = json.loads(x)
            rows[r["name"]] = r
    return home, rows


# -- what is in and what is out

def select(base, spec):
    g = base.g
    pick = lambda sel: {i for i in range(len(g.names)) if D.matcher(sel)(g, i)}          # noqa: E731
    for s in [*spec["withhold"], *spec["include"]]:
        if not pick([s]):
            raise Refused(f"nothing is called {s}")
    named = pick(spec["withhold"]) if spec["withhold"] else set()
    out = {i: "named" for i in named}
    while True:
        before = len(out)
        if spec["copies"]:
            for i in list(out):
                for j, how in base.copies(i) if i in named else [(j, "same content") for j in base.by_digest[g.rows[i]["digest"]]]:
                    out.setdefault(j, f"{how}: {g.names[i]}")
        if spec["clients"]:
            for j in base.clients(out):
                out.setdefault(j, "client")
        if len(out) == before:
            break
    said = g.view(("statement", "body"))
    keep = pick(spec["include"]) if spec["include"] else set(range(len(g.names)))
    keep = {i for i in D.reach(said, keep - set(out)) if i not in out}
    return keep, out


def shown_at(spec, stage):
    on = set()
    for s in spec["stages"][:stage]:
        on |= {k for k, v in s.items() if v}
    return on


# -- telling words

def telling(g, keep, out, extra=()):
    """Words that point to what is withheld: full names, and those parts of its names that nothing shown has."""
    parts = lambda n: set(re.sub(r"^_private\..*?\.0\.", "", n).split("."))          # noqa: E731
    seen = set()
    for i in keep:
        seen |= parts(g.names[i]) | set((g.rows[i]["module"] or "").split("."))
    tell = {}
    for i in out:
        name = re.sub(r"^_private\..*?\.0\.", "", g.names[i])
        tell[name] = name
        for p in parts(name) | set((g.rows[i]["module"] or "").split(".")):
            if p not in seen and len(p) > 3:
                tell.setdefault(p, name)
    tell.update({w: "a word of the specification" for w in extra})
    return tell


def mentions(text, tell):
    """The telling words a text holds, whole words only."""
    found = set()
    for m in re.finditer(r"[^\W\d][\w'!?₀-₉]*(\.[^\W\d][\w'!?₀-₉]*)*", text):
        whole = m.group(0)
        bits = whole.split(".")
        for a in range(len(bits)):
            for b in range(a + 1, len(bits) + 1):
                x = ".".join(bits[a:b])
                if x in tell:
                    found.add(x)
    return found | {w for w in tell if tell[w] == "a word of the specification" and re.search(rf"(?<!\w){re.escape(w)}(?!\w)", text, re.I)}


def renaming(g, keep):
    names, mods, count = {}, {}, collections.Counter()
    for i in sorted(keep, key=lambda i: tree.digest(g.rows[i]["digest"] + g.names[i])):        # an order that says nothing
        letter = "T" if g.rows[i]["kind"] == "theorem" else "D"
        count[letter] += 1
        names[g.names[i]] = f"{letter}{count[letter]}"
    for k, m in enumerate(sorted({g.rows[i]["module"] or "" for i in keep}, key=tree.digest), 1):
        mods[m] = f"M{k}"
    return names, mods


def neutral(text, names, private, near=()):
    """`text` with every declaration's name replaced.  Lean prints a name without the namespaces it stands in: such a short name is
    read as the one of `near` (what the declaration refers to) that ends in it.  A name of this population that is still not
    settled is put as `?`."""
    short = collections.defaultdict(set)
    for n in near:
        bits = n.split(".")
        for k in range(1, len(bits)):
            short[".".join(bits[k:])].add(n)

    def one(m):
        whole = m.group(0)
        bits = whole.split(".")
        for b in range(len(bits), 0, -1):
            got = short.get(".".join(bits[:b]), ())
            if ".".join(bits[:b]) not in names and len(got) == 1:
                bits = [*next(iter(got)).split("."), *bits[b:]]
                break
        for b in range(len(bits), 0, -1):                          # the longest leading part that is a declaration
            head = ".".join(bits[:b])
            if head in names:
                return names[head] + "".join("." + f"part{k}" for k, _ in enumerate(bits[b:], 1))
        return "?" if set(bits) & private else whole
    return re.sub(r"(?<![\w.])[^\W\d][\w'!?₀-₉]*(\.[^\W\d][\w'!?₀-₉]*)*", one, text)


# -- deriving the reader's part

def derive(base, spec, keep, out, stage):
    g = base.g
    home, F = facts_of(g)
    on = shown_at(spec, stage)
    tell = telling(g, keep, out, spec["words"])
    names, mods = renaming(g, keep) if spec["names"] == "neutral" else ({}, {})
    cap = set()
    if names:
        everyday = {"Type", "Prop", "Sort", "List", "Set", "Bool", "Nat", "Finset", "Fin", "Option"}
        for n in names:
            cap |= {p for p in n.split(".") if len(p) > 2} - everyday
    call = lambda i: names.get(g.names[i], g.names[i])          # noqa: E731
    rows, blanked = [], collections.Counter()
    sources = {}
    layers = (["statement"] if "statements" in on else []) + (["body"] if "bodies" in on else []) + (["proof"] if "proof_uses" in on else [])
    mask = {"statement": 1 | 8, "body": 2 | 16, "proof": 4 | 32}
    for i in sorted(keep, key=lambda i: call(i) if not names else (call(i)[0], int(call(i)[1:]))):
        r, f = g.rows[i], F[g.names[i]]
        row = {"name": call(i), "kind": r["kind"], "module": mods.get(r["module"] or "", r["module"])}
        if f.get("established") not in (None, "-"):
            row["established"] = f["established"]
        near = [g.names[i], *(g.names[j] for j in g.out[i] if j in keep)]
        put = (lambda t: neutral(t, names, cap, near)) if names else (lambda t: t)          # noqa: E731,B023
        text = {}
        if "statements" in on:
            text["sig"] = f.get("sig")
            text["parts"] = f.get("parts")
        if "bodies" in on:
            text["value"] = f.get("value")
        if "docs" in on and not names:
            text["doc"] = f.get("doc")
        for k, v in text.items():
            if not v:
                continue
            hit = mentions(v if isinstance(v, str) else "\n".join(v), tell)
            if hit:
                blanked[k] += 1                    # words of a docstring; a statement that names something withheld would be a client
                if k != "doc":
                    raise SystemExit(f"{g.names[i]} still speaks of {sorted(hit)[:3]} in its {k}: a defect of this program or of the dependencies read")
                continue
            row[k] = put(v) if isinstance(v, str) else [put(x) for x in v]
        if layers:
            row["uses"] = {x: sorted(call(j) for j, b in g.out[i].items() if b & mask[x] and j in keep) for x in layers}
        if "proofs" in on and r["tier"] == "research" and r["line"]:
            rel = base.rel(i)
            if rel not in sources:
                sources[rel] = (tree.ROOT / rel).read_text(encoding="utf-8").split("\n")
            own = "\n".join(sources[rel][r["line"] - 1:r["end"]])
            if mentions(own, tell):
                own = re.sub(r"/-.*?-/|--[^\n]*", "", own, flags=re.S)
                blanked["source comments"] += 1
            if not mentions(own, tell):
                row["source"] = own
            else:
                blanked["source"] += 1
        rows.append(row)
    doc = {"stage": stage, "stages": len(spec["stages"]), "shown": {"what": sorted(on) or ["names"], "layers": layers, "names": spec["names"]},
           "instruments": [i for i in spec["instruments"] if i != "leads" or "leads" in on],
           "counts": dict(collections.Counter(r["kind"] for r in rows)),
           "note": "This is a selection. A declaration can refer to Mathlib, and to things this selection leaves out for reasons of size.",
           "declarations": rows}
    if "leads" in on:
        doc["leads"] = leads(home, g, keep, call)
    return doc, dict(blanked)


def leads(home, g, keep, call):
    """Leads all of whose declarations are here, in an order computed from them alone."""
    out = []
    here = {g.names[i]: i for i in keep}
    for name in ("leads.json", "more.json"):
        doc = tree.read_json(home / "reasoning" / name)
        for x in doc.get("leads") or []:
            ns = [*(x.get("names") or []), *([x["theorem"]] if x.get("theorem") else [])]
            if ns and all(n in here for n in ns):
                got = (x.get("trial") or {}).get("result")
                out.append((x["kind"], -len(set(ns)), sorted({call(here[n]) for n in ns}), got))
    return [{"kind": k, "names": ns, **({"tried_in_lean": t} if t else {})} for k, _, ns, t in sorted(out, key=lambda x: (x[0], x[1], x[2]))]


def write_reader(room, doc):
    reader = room / "reader"
    reader.mkdir(parents=True, exist_ok=True)
    raw = json.dumps(doc, ensure_ascii=False, sort_keys=True).encode()
    (reader / "table.json.gz").write_bytes(gzip.compress(raw, 9, mtime=0))
    shutil.copyfile(HERE / "room_reader.py", reader / "room_reader.py")


def home_of(name):
    room = ROOMS / name
    if not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,40}", name) or not (room / "key" / "KEY.json").is_file():
        raise Refused(f"no room {name}")
    return room, tree.read_json(room / "key" / "KEY.json")


def load(key, where=None):
    base = I.Base(where)
    if D.identity(base.g)["digest"] != key["of"]["digest"]:
        raise Refused("the population served now is not the one this room was made from: make it again under another id")
    g = base.g
    return base, {g.at[n] for n in key["shown"]}, {g.at[n]: how for n, how in key["withheld"].items()}


def make(spec, where=None):
    room = ROOMS / spec["id"]
    if (room / "key").is_dir():
        raise Refused(f"room {spec['id']} exists: a comparison must not change under its readers. Take another id")
    base = I.Base(where)
    g = base.g
    keep, out = select(base, spec)
    if not keep:
        raise Refused("nothing is left to read")
    doc, blanked = derive(base, spec, keep, out, 1)
    write_reader(room, doc)
    stuck = sorted(g.names[i] for i in out if g.rows[i]["tier"] != "research")
    key = {"schema": SCHEMA, "spec": spec, "of": D.identity(g), "keys": D.bound(g, ("room.py", "room_reader.py", "intervene.py"), spec=spec),
           "stage": 1, "opened": [time.time()], "shown": sorted(g.names[i] for i in keep), "withheld": {g.names[i]: how for i, how in sorted(out.items())},
           "blanked": blanked, "adopted_and_withheld": stuck, "table": [tree.file_sha(room / "reader" / "table.json.gz")],
           "names": renaming(g, keep)[0] if spec["names"] == "neutral" else {}}
    (room / "key").mkdir(parents=True)
    tree.write_json(room / "key" / "KEY.json", key)
    return room, key


def summary(room, key):
    how = collections.Counter("named" if v == "named" else "client" if v == "client" else "copy or equivalent" for v in key["withheld"].values())
    return {"schema": SCHEMA, "room": room.name, "of": key["of"], "shown": len(key["shown"]), "withheld": dict(how), "stage": key["stage"],
            "stages": len(key["spec"]["stages"]), "table_sha256": key["table"][-1], "docstrings_and_comments_left_out": key["blanked"],
            **({"partial": f"{len(key['adopted_and_withheld'])} withheld declarations belong to the adopted release: the reader's part leaves them out, "
                           "and Lean in any workspace still has them"} if key["adopted_and_withheld"] else {}),
            "reader": str((room / "reader").relative_to(tree.REPO)), "isolation": "content checked by `check`; independent only where the packed file is all the reader has"}


# -- leaks

def inspect(reader, key, base, keep, out):
    """Every way something withheld is still in the reader's directory: [(how, where, what)]."""
    g = base.g
    found = []
    files = {p.relative_to(reader).as_posix() for p in reader.rglob("*") if p.is_file()}
    for extra in sorted(files - {"table.json.gz", "room_reader.py", "log.jsonl"}):
        found.append(("a file the room did not make", extra, ""))
    if tree.file_sha(reader / "room_reader.py") != tree.file_sha(HERE / "room_reader.py"):
        found.append(("the reader's program is not this checkout's", "room_reader.py", ""))
    if tree.file_sha(reader / "table.json.gz") != key["table"][-1]:
        found.append(("the table is not the one recorded", "table.json.gz", ""))
    doc = json.loads(gzip.decompress((reader / "table.json.gz").read_bytes()))
    tell = telling(g, keep, out, key["spec"]["words"])
    own = {v: k for k, v in key["names"].items()}
    gone = {g.names[i] for i in out}
    digests = {g.rows[i]["digest"]: g.names[i] for i in out}
    _, F = facts_of(g)
    says = collections.defaultdict(set)
    for i in out:
        if g.rows[i]["kind"] == "theorem":              # what a definition's signature says is only its type
            says[plain_sig(F[g.names[i]])].add(g.names[i])
    known = {g.names[i] for i in keep}
    for r in doc["declarations"]:
        real = own.get(r["name"], r["name"])
        if real not in known:
            found.append(("a declaration the room did not show", r["name"], real))
        i = g.at.get(real)
        if i is not None and g.rows[i]["digest"] in digests:
            found.append(("another name for something withheld", r["name"], digests[g.rows[i]["digest"]]))
        if not key["names"] and r["kind"] == "theorem" and r.get("sig") and plain_sig(r) in says:
            found.append(("says word for word what something withheld says", r["name"], sorted(says[plain_sig(r)])[0]))
        for x in {n for ns in (r.get("uses") or {}).values() for n in ns}:
            if own.get(x, x) in gone or own.get(x, x) not in known:
                found.append(("a use of something not shown", r["name"], x))
    for r in doc["declarations"]:
        for k, v in r.items():
            for w in mentions(json.dumps(v, ensure_ascii=False).replace("\\n", " "), tell):
                found.append(("a telling word", f"{r['name']}.{k}", w))
    rest = json.dumps({k: v for k, v in doc.items() if k != "declarations"}, ensure_ascii=False)
    found += [("a telling word", "the table's other parts", w) for w in mentions(rest, tell)]
    if key["names"]:
        text = json.dumps(doc["declarations"], ensure_ascii=False)
        real = {n for n in key["names"]}
        for m in set(re.findall(r"[^\W\d][\w'!?₀-₉]*(?:\.[^\W\d][\w'!?₀-₉]*)+", text)):
            if m in real:
                found.append(("a real name in a neutral room", "the table", m))
    return found


def plain_sig(r):
    """What a row says, without its own name."""
    return re.sub(r"\s+", " ", (r.get("sig") or "").replace(r.get("name") or "\0", "", 1)).strip()


def fallback(reader):
    """Whether the reader's program can be made to look elsewhere: it is asked to, after it has confined itself."""
    code = ("import sys, runpy, pathlib; p = pathlib.Path(sys.argv[1]); sys.path.insert(0, str(p));\nimport room_reader as R; R.confine(p)\n"
            "import json; got = []\n"
            "for f in ('/lab/corpus/current/EDITION.json', '/work/VERSIONS.json', '/etc/hostname', sys.argv[2]):\n"
            "    try: open(f).read(1); got.append(f)\n"
            "    except OSError as e: pass\n"
            "try:\n    import subprocess; subprocess.run(['true']); got.append('a program')\nexcept OSError: pass\n"
            "try:\n    import socket; socket.socket().connect(('127.0.0.1', 9)); got.append('the network')\n"
            "except PermissionError: pass\nexcept OSError: got.append('the network')\n"
            "print(json.dumps(got))")
    p = subprocess.run([sys.executable, "-I", "-B", "-c", code, str(reader.resolve()), str((reader.parent / "key" / "KEY.json").resolve())], capture_output=True, text=True)
    if p.returncode:
        raise SystemExit("the reader's confinement could not be tried: " + p.stderr[-800:])
    return json.loads(p.stdout)


def plant(room, key, base, keep, out):
    """One leak of each kind in a copy of the reader's part, and whether `inspect` names it."""
    g = base.g
    victim = min(out, key=lambda i: (out[i] != "named", i))
    _, F = facts_of(g)
    f, name = F[g.names[victim]], g.names[victim]
    doc = json.loads(gzip.decompress((room / "reader" / "table.json.gz").read_bytes()))
    first = doc["declarations"][0]
    already = set(inspect(room / "reader", key, base, keep, out))
    cases = {
        "its name in a docstring": lambda d: d["declarations"][0].update(doc=f"See `{name}`."),
        "its statement under another name": lambda d: d["declarations"].append({**first, "name": "Another.name", "sig": (f.get("sig") or "").replace(name, "Another.name")}),
        "it in a list of uses": lambda d: d["declarations"][0].setdefault("uses", {}).setdefault("statement", []).append(name),
        "it in the leads": lambda d: d.update(leads=[{"kind": "same_goal", "names": [name]}]),
        "a cached file": None}
    res = {}
    for what, put in cases.items():
        there = room / "key" / "planted"
        shutil.rmtree(there, ignore_errors=True)
        shutil.copytree(room / "reader", there)
        if put is None:
            (there / "index.json").write_text(json.dumps({name: 1}))
        else:
            d = json.loads(json.dumps(doc))
            put(d)
            (there / "table.json.gz").write_bytes(gzip.compress(json.dumps(d, ensure_ascii=False, sort_keys=True).encode(), 9, mtime=0))
        got = inspect(there, {**key, "table": [tree.file_sha(there / "table.json.gz")]}, base, keep, out)
        res[what] = sorted({h for h, _, _ in set(got) - already})
        shutil.rmtree(there)
    return res


def check(name, planted=False, where=None):
    room, key = home_of(name)
    base, keep, out = load(key, where)
    found = inspect(room / "reader", key, base, keep, out)
    away = fallback(room / "reader")
    moved = D.changed(key["keys"], D.bound(base.g, ("room.py", "room_reader.py", "intervene.py"), spec=key["spec"]))
    res = {**summary(room, key), "standing": "stale" if moved else "current", **({"changed": moved} if moved else {}), "leaks": [{"how": h, "where": w, "what": x} for h, w, x in found[:50]], "leak_count": len(found),
           "reached_outside_when_asked_to": away, "clean": not found and not away}
    if planted and not out:
        res["planted"] = "nothing is withheld here, so there is nothing to plant"
    elif planted:
        res["planted"] = plant(room, key, base, keep, out)
        res["planted_all_caught"] = all(res["planted"].values())
    return res


# -- disclosure, packing

def open_next(name, where=None):
    room, key = home_of(name)
    if key["stage"] >= len(key["spec"]["stages"]):
        raise Refused("every stage is open")
    base, keep, out = load(key, where)
    doc, key["blanked"] = derive(base, key["spec"], keep, out, key["stage"] + 1)
    write_reader(room, doc)
    key["stage"] += 1
    key["opened"].append(time.time())
    key["table"].append(tree.file_sha(room / "reader" / "table.json.gz"))
    tree.write_json(room / "key" / "KEY.json", key)
    return {**summary(room, key), "opened": sorted(shown_at(key["spec"], key["stage"]))}


def pack(name, out):
    room, key = home_of(name)
    code = (room / "reader" / "room_reader.py").read_text(encoding="utf-8")
    line = "PACKED = None               # a packed reader carries its table here\n"
    if code.count(line) != 1:
        raise SystemExit("room_reader.py has no place for a table")
    data = base64.b64encode((room / "reader" / "table.json.gz").read_bytes()).decode()
    text = code.replace(line, f'PACKED = "{data}"\n')
    out = pathlib.Path(out)
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(text, encoding="utf-8")
    return {"room": name, "stage": key["stage"], "written": str(out), "bytes": len(text.encode()), "sha256": tree.file_sha(out)}


# -- Lean in the room

def build(name, jobs, where=None):
    """The files of the room's population, without what is withheld, compiled in a checkout of its own.  What no longer elaborates
    without it (a proof by automation that found it, a command that names it) goes too, and is recorded in the key."""
    room, key = home_of(name)
    base, keep, out = load(key, where)
    g = base.g
    files = {base.rel(i) for i in keep if g.rows[i]["tier"] == "research"}
    graph, _, _ = tree.graph()
    todo, need = list(files), set()
    while todo:
        r = todo.pop()
        if r not in need:
            need.add(r)
            todo += graph[r]
    held = {i for i in out if g.rows[i]["tier"] == "research" and base.rel(i) in need}
    plan = {"touched": held, "gone": held, "copies": {}, "clients": {}, "files": need, "edited": {base.rel(i) for i in held}, "importers_not_rebuilt": []}
    run = I.Run(base, {"id": name, "edits": []}, plan, jobs, room=True, home=room / "key" / "lean")
    run.go()
    also = sorted(run.cut)
    lost = sorted(set(also) & set(key["shown"]))
    present = set()
    run.copy.tool("finder.py", "dump", "-j", min(jobs, 3))
    index = tree.read_json(run.copy.data / "dump" / "INDEX.json")
    for u in index["units"].values():
        if u["state"] == "ok" and u["tier"] == "research":
            with (run.copy.data / "dump" / u["dump"]).open(encoding="utf-8") as fh:
                present |= {json.loads(x)["name"] for x in fh}
    still = sorted(present & {g.names[i] for i in held})
    if still:
        raise SystemExit(f"withheld declarations are in the room's modules: {still[:5]}")
    key["lean"] = {"modules": len(need), "rounds": run.rounds, "left_out_because_they_no_longer_elaborate": also, "of_those_shown_to_the_reader": lost,
                   "other_commands_taken_out": run.commands, "withheld_absent": True}
    tree.write_json(room / "key" / "KEY.json", key)
    return {"room": name, **{k: v for k, v in key["lean"].items() if k != "other_commands_taken_out"}, "commands_taken_out": len(run.commands)}


def attempt(name, path, by, jobs):
    room, key = home_of(name)
    if "lean" not in key:
        raise Refused("room.py build first")
    copy = I.Copy(room / "key" / "lean" / "repo")
    text = pathlib.Path(path).read_text(encoding="utf-8")
    back = {v: k for k, v in key["names"].items()}
    if back:
        text = re.sub(r"(?<![\w.])[DT]\d+(?![\w.])", lambda m: "_root_." + back[m.group(0)] if m.group(0) in back else m.group(0), text)
    stem = "Try" + tree.digest(text)[:12]
    rel = f"RoomTry/{stem}.lean"
    imports = [x for x in text.split("\n") if re.match(r"import\b", x)]
    own = [x for x in imports if re.match(rf"import\s+{tree.SETTINGS['tree_root']}\b", x)]
    rows = tree.read_json(copy.data / "build" / "STATUS.json")
    mods = sorted(tree.module_of(r) for r, x in rows.items() if x.get("ok") and not r.startswith("RoomTry/"))
    body = "\n".join(x for x in text.split("\n") if x not in imports)
    (copy.root / "RoomTry").mkdir(exist_ok=True)
    (copy.root / rel).write_text("\n".join([*(x for x in imports if x not in own), *(f"import {m}" for m in mods)]) + "\n" + body, encoding="utf-8")
    shift = len(imports) - len(own) + len(mods) - len(imports)
    row = copy.build([rel], jobs)[rel]
    errors = [{"line": ((m.get("pos") or {}).get("line") or 0) - shift, "says": neutral(m["data"], key["names"], set()) if back else m["data"]}
              for m in row.get("errors") or []]
    res = {"room": name, "file": tree.digest(text)[:16], "elaborates": bool(row.get("ok")), "errors": errors, "sorry": row.get("sorry")}
    used, odd, wrote = set(), set(), []
    if row.get("ok"):
        copy.tool("finder.py", "dump", "-j", 2)
        index = tree.read_json(copy.data / "dump" / "INDEX.json")
        u = next(u for u in index["units"].values() if u.get("module", "").endswith("." + stem))
        with (copy.data / "dump" / u["dump"]).open(encoding="utf-8") as fh:
            for x in fh:
                d = json.loads(x)
                used |= set(d["type"]["c"]) | set((d.get("value") or {}).get("c", ()))
                odd |= set(d.get("axioms") or ()) - I.STANDARD
                if (d.get("own") or {}).get("kind") != "generated":
                    wrote.append(d["name"])
        shown = set(key["shown"])
        used = sorted(key["names"].get(n, n) for n in used & shown)
        res.update(declares=wrote, uses=used, verified=not odd and not row.get("sorry"), **({"axioms": sorted(odd)} if odd else {}))
    (copy.root / rel).unlink()
    with (room / "key" / "tries.jsonl").open("a", encoding="utf-8") as fh:
        fh.write(json.dumps({"at": round(time.time(), 1), "by": by, "secs": row.get("secs"), **res}, ensure_ascii=False) + "\n")
    return res


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--from", dest="where")
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("make").add_argument("spec")
    p = sub.add_parser("check"); p.add_argument("id"); p.add_argument("--plant", action="store_true")
    sub.add_parser("open").add_argument("id")
    p = sub.add_parser("ask"); p.add_argument("id"); p.add_argument("words", nargs=argparse.REMAINDER)
    p = sub.add_parser("pack"); p.add_argument("id"); p.add_argument("--out", required=True)
    p = sub.add_parser("build"); p.add_argument("id"); p.add_argument("-j", type=int, default=3)
    p = sub.add_parser("try"); p.add_argument("id"); p.add_argument("file"); p.add_argument("--by"); p.add_argument("-j", type=int, default=2)
    a = ap.parse_args(argv)
    if a.cmd == "make":
        res = summary(*make(read_spec(a.spec), a.where))
    elif a.cmd == "check":
        res = check(a.id, a.plant, a.where)
    elif a.cmd == "open":
        res = open_next(a.id, a.where)
    elif a.cmd == "ask":
        room, _ = home_of(a.id)
        return subprocess.run([sys.executable, "-I", "-B", str(room / "reader" / "room_reader.py"), *a.words], cwd=room / "reader").returncode
    elif a.cmd == "pack":
        res = pack(a.id, a.out)
    elif a.cmd == "build":
        res = build(a.id, a.j, a.where)
    else:
        res = attempt(a.id, a.file, a.by, a.j)
    print(json.dumps(res, indent=1, ensure_ascii=False))
    return 1 if a.cmd == "check" and not res["clean"] else 0


if __name__ == "__main__":
    sys.exit(main())
