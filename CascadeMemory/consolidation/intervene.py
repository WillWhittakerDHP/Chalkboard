#!/usr/bin/env python3
"""What happens to the mathematics when something is taken away, weakened or replaced: tried in a disposable copy.

    intervene.py plan SPEC.json              what would be affected and what it costs; changes nothing
    intervene.py run SPEC.json [-j N]        do it in a copy, rebuild the clients, and say what became of each
    intervene.py control SPEC.json           the same files rebuilt with nothing changed: every difference would be the instrument's
    intervene.py replay ID [-j N]            do a finished run again in a new copy: is the outcome the same?
    intervene.py show ID [--state STATE] [--offset N] [--limit N]        the clients of a finished run
    intervene.py drop ID                     delete a run's copy

Every result has `keys`, the digests of all it rests on (population, Lean files, foundation, Lean, programs, families, spec), and
`record`, a digest of the result itself.  `show` and `replay` compare the keys with what is here now and say `current` or `stale`, and
what changed; `replay` says apart from that whether the outcome is reproduced.  An interrupted run goes on only under the same keys.

A run lives in `.work/experiments/<id>/`: a small checkout of its own with its own build directory.  The tracked files
and the ordinary build are only read.  An interrupted `run` goes on when it is called again.

SPEC.json:

    {"id": "short-name",
     "edits":   [ … ],            what is changed, in order
     "repairs": [ … ],            the same kinds of change, applied as well and reported apart: your answers to what broke
     "goals":   ["A.theorem", …], what must still be proved, and say what it said
     "copies":  "report" | "withhold",       other declarations with the same content as one withheld (default: report)
     "rebuild": "clients" | "importers",     which files to rebuild: those with a known client, or every file that imports
                                             an edited one (default: clients)
     "attempt": false | true}     offer each broken proof to Lean's general automation, and say what it closes

An edit is one of

    {"withhold": "A.b"}                                   the declaration is not there
    {"replace": "A.b", "with": "theorem b …"}             its whole source text is this instead (a weaker law, another construction)
    {"change": "A.b", "find": "…", "put": "…"}            one passage of its source, which must occur once
    {"before" | "after": "A.b", "text": "…"}              Lean put beside it (an adapter, a lemma)
    {"import": "Module", "into": "A/File.lean"}           an import

What becomes of a client, each decided by Lean:

    kept       it elaborates and says what it said.  With `given`: it rests on the broken theorems named there, whose
               statements are assumed.  With `rerouted`: its proof now names other declarations than before
    restated   it elaborates, with the same words over a construction that changed: not the same claim
    broken     its statement still elaborates and its proof does not: the messages are Lean's, with the open goals.  Its
               statement is then assumed, so that what follows from it can be told apart from what fails by itself
    closed     (with `attempt`) broken, and general automation proves it in this copy
    unstated   its statement, or a definition itself, does not elaborate without what was changed
    not rebuilt    a known client outside the files rebuilt

A broken proof shows that this proof needed what was changed.  It does not show that the statement does: another proof
may exist, and `alternatives` names declarations with the same content or proved equivalent that could serve.

Checked before anything is reported (`guards`): the withheld declarations are absent from every module the copy
compiled; no declaration kept rests on an unexpected axiom; and other declarations with a withheld one's content are named,
with who uses them.  Modules that import an edited file and hold no known client are counted when they are not rebuilt: a
notation, a macro or a `simp` set can reach them, and compiled references do not show it."""
import argparse
import collections
import hashlib
import json
import os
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

SCHEMA = "CASCADE-INTERVENTION-1"
RUNS = tree.REPO / ".work" / "experiments"
TOOLS = "CascadeMemory/consolidation"
BESIDE = ("VERSIONS.json", "CascadeLab/cascadelab/directory/DeclTrace.body.lean", "ci/commission-labels.json",
          "CascadeServer/research/commission_labels.py")
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
COMMAND = re.compile(r"(@\[|/--|/-!|(private|protected|noncomputable|unsafe|partial|scoped|local|public|nonrec)\b|(theorem|lemma|def|abbrev|instance|structure|class|"
                     r"inductive|example|opaque|axiom|variable|open|namespace|end|section|attribute|set_option|notation|infix[lr]?|prefix|"
                     r"postfix|macro|macro_rules|syntax|elab|elab_rules|deriving|mutual|universe|export|import|omit|include|run_cmd|initialize)\b|#)")
IN = re.compile(r"\s*(open|set_option|variable|omit|include|attribute|local|scoped)\b.*\bin\s*$")


def automation(defs):
    """The general tactics a broken proof is offered, with the definitions its statement names open to them."""
    named = ", ".join(sorted(defs))
    return "by\n  first\n  | omega\n  | grind\n" + (f"  | grind [{named}]\n  | simp_all [{named}]\n" if named else "  | simp_all\n") + "  | aesop\n  | exact?\n"


class Refused(SystemExit):
    pass


# -- a disposable checkout

class Copy:
    """A small checkout of the tree and its tools in `home`, with a build and scratch directory of its own."""

    def __init__(self, home):
        self.home = pathlib.Path(home).resolve()
        self.root = self.home / tree.SETTINGS["tree_root"]
        self.data = self.home / ".work" / "consolidation"

    def make(self, seed=True):
        if self.home.exists():
            shutil.rmtree(self.home)
        for rel in tree.files():
            to = self.root / rel
            to.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(tree.ROOT / rel, to)
        (self.home / TOOLS).mkdir(parents=True, exist_ok=True)
        for p in HERE.iterdir():
            if p.suffix in (".py", ".lean", ".json"):
                shutil.copyfile(p, self.home / TOOLS / p.name)
        for rel in BESIDE:
            if (tree.REPO / rel).is_file():
                (self.home / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(tree.REPO / rel, self.home / rel)
        if seed:
            for part in ("build", "dump", "tool"):
                self.link(tree.DATA / part, self.data / part)
        return self

    @staticmethod
    def link(src, dst):
        """The files of a finished stage, as read-only links: the tools unlink what they make again."""
        if not src.is_dir():
            return
        for folder, below, names in os.walk(src):
            below[:] = [d for d in below if not d.startswith(".")]          # a tool's own scratch lists
            to = dst / os.path.relpath(folder, src)
            to.mkdir(parents=True, exist_ok=True)
            for n in names:
                a = pathlib.Path(folder) / n
                if n.endswith((".json", "LOCK", ".pending", ".tmp")) or a.is_symlink():
                    if n.endswith(".json"):
                        shutil.copyfile(a, to / n)              # receipts are rewritten in place
                    continue
                if n != "dump":                                 # the reader itself must stay executable and is never rewritten
                    a.chmod(0o444)
                os.link(a, to / n)

    def tool(self, name, *args, ok=(0,), timeout=None):
        env = {k: v for k, v in os.environ.items() if not k.startswith("CASCADE_CONSOLIDATION_")}
        p = subprocess.run([sys.executable, "-I", "-B", str(self.home / TOOLS / name), *map(str, args)], text=True,
                           capture_output=True, cwd=self.home, env=env, timeout=timeout)
        if p.returncode not in ok:
            raise SystemExit(f"{name} {args[0] if args else ''} failed in the copy (exit {p.returncode}): " + (p.stdout + p.stderr).strip()[-2500:])
        return p.stdout

    def build(self, rels, jobs):
        self.tool("tree.py", "build", "-j", jobs, "--quiet", "--only", *sorted(rels), ok=(0, 1))
        receipt = tree.read_json(self.data / "build" / "BUILD.json")
        if receipt.get("state") != "complete":
            raise SystemExit("the build in the copy did not finish")
        return tree.read_json(self.data / "build" / "STATUS.json")


# -- source text by declaration

def statement_end(text):
    """Where a theorem's proof starts in its source: the first `:=`, `where` or line-initial `|` outside brackets, strings and
    comments; None when there is none."""
    i, n, depth, started = 0, len(text), 0, False
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            d, i = 1, i + 2
            while i < n and d:
                d, i = (d + 1, i + 2) if text[i:i + 2] == "/-" else (d - 1, i + 2) if text[i:i + 2] == "-/" else (d, i + 1)
            continue
        if two == "--":
            i = (text.find("\n", i) + 1) or n
            continue
        c = text[i]
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
        elif c in "([{⟨⦃":
            depth += 1
        elif c in ")]}⟩⦄":
            depth -= 1
        elif not depth and re.match(r"(theorem|lemma)\b", text[i:]) and (not i or not text[i - 1].isalnum()):
            started = True
        elif started and not depth and (two == ":=" or re.match(r"where\b", text[i:]) and not text[i - 1].isalnum()
                                        or c == "|" and not text[text.rfind("\n", 0, i) + 1:i].strip() and text[i + 1:i + 2] == " "):
            return i
        i += 1
    return None


class Source:
    """One file and the changes made to it, each over whole lines of the original; `place` finds what a line of the
    changed text belongs to."""

    def __init__(self, rel, text, decls):
        self.rel, self.text = rel, text
        self.lines = text.split("\n")
        self.decls = sorted(decls, key=lambda d: (d["line"], -d["end"]))        # name, line, end, kind
        self.at = {d["name"]: d for d in self.decls}
        self.ops = {}            # name -> text put in place of its lines ("" is none)
        self.beside = collections.defaultdict(lambda: ([], []))
        self.blank = set()       # original lines of other commands taken out
        self.imports = []
        self.spaces = []

    def own(self, name):
        d = self.at[name]
        return "\n".join(self.lines[d["line"] - 1:d["end"]])

    def lead(self, d):
        """Lines just above that belong to the same command (`open X in`)."""
        k = d["line"] - 1
        while k and IN.match(self.lines[k - 1]):
            k -= 1
        return k

    def render(self):
        """(text, map): `map[k]` is what line k+1 of the text came from: ("decl", name), ("line", original line) or None."""
        out, src = [], []
        put = {}
        for name, text in self.ops.items():
            d = self.at[name]
            put[(d["line"] - 1 if text else self.lead(d), d["end"])] = (name, text)
        before = {(self.lead(self.at[n])): (n, b) for n, (b, _) in self.beside.items() if b}
        after = {self.at[n]["end"]: (n, a) for n, (_, a) in self.beside.items() if a}
        owner = {}
        for d in self.decls:
            for k in range(d["line"] - 1, d["end"]):
                owner[k] = d["name"]                       # the innermost one last

        def add(text, what):
            for line in text.split("\n"):
                out.append(line)
                src.append(what)
        spans = sorted(put)
        k, n = 0, len(self.lines)
        last_import = max((i for i, x in enumerate(self.lines[:400]) if re.match(r"(public\s+)?(meta\s+)?import\b", x)), default=-1)
        if last_import < 0:
            self._imports(add)
        while k < n:
            if k in before:
                for text in before[k][1]:
                    add(text, ("beside", before[k][0]))
            hit = next((s for s in spans if s[0] == k), None)
            if hit:
                name, text = put[hit]
                if text:
                    add(text, ("decl", name))
                k = hit[1]
            else:
                if k not in self.blank:
                    add(self.lines[k], ("decl", owner[k]) if k in owner else ("line", k))
                k += 1
            if k in after:
                for text in after[k][1]:
                    add(text, ("beside", after[k][0]))
            if k - 1 == last_import and last_import >= 0:
                self._imports(add)
        return "\n".join(out), src

    def _imports(self, add):
        for m in self.imports:
            add(f"import {m}", None)
        for s in self.spaces:
            add(f"namespace {s}\nend {s}", None)

    def command(self, k):
        """The original lines of the command that holds line k (0-based): from its first line to the next command's."""
        a = k
        while a and not COMMAND.match(self.lines[a]):
            a -= 1
        while a and IN.match(self.lines[a - 1]):
            a -= 1
        b = k + 1
        while b < len(self.lines) and not COMMAND.match(self.lines[b]):
            b += 1
        return range(a, b)


# -- the population a run is made on

class Base:
    def __init__(self, where=None):
        self.g = D.load(where)
        fresh = D.freshness(self.g)
        if fresh["checkout_is_what_was_read"] is not True:
            raise Refused("the dependencies known here are not of the Lean files here (" + str(fresh.get("why")) + "): start from a workspace "
                          "on the served corpus revision, or run tree.py build and finder.py dump and pass --from dump")
        self.prefix = tree.TREE_PREFIX
        self.by_file = collections.defaultdict(list)
        for i, r in enumerate(self.g.rows):
            if r["tier"] == "research":
                self.by_file[r["file"][len(self.prefix):]].append(i)
        self.by_digest = collections.defaultdict(list)
        for i, r in enumerate(self.g.rows):
            self.by_digest[r["digest"]].append(i)

    def rel(self, i):
        return self.g.rows[i]["file"][len(self.prefix):]

    def decls(self, rel):
        return [{"name": self.g.names[i], "line": self.g.rows[i]["line"], "end": self.g.rows[i]["end"], "kind": self.g.rows[i]["kind"]}
                for i in self.by_file.get(rel, ()) if self.g.rows[i]["line"]]

    def clients(self, nodes):
        """{node: distance} for everything that refers to one of them, directly or not, in any layer."""
        seen = D.reach(self.g.view(reverse=True), set(nodes))
        return {i: d for i, (d, _) in seen.items() if d}

    def copies(self, i):
        """Other declarations with this one's content, or stated equivalent to it: [(node, how)]."""
        out = {j: "same content" for j in self.by_digest[self.g.rows[i]["digest"]] if j != i}
        name = self.g.names[i]
        for f in self.families().get(name, ()):
            for m in f["members"]:
                j = self.g.at.get(m["name"])
                if j is not None and j != i:
                    out.setdefault(j, f["class"])
        return sorted(out.items())

    def families(self):
        if not hasattr(self, "_families"):
            import families
            home = D.EDITION / "index" if D.EDITION.is_dir() else tree.INDEX
            self._families = collections.defaultdict(list)
            for p in sorted(pathlib.Path(home).glob("families.*.json")):
                for f in tree.read_json(p).values():
                    if f["class"] in families.SAME:
                        for m in f["members"]:
                            self._families[m["name"]].append(f)
        return self._families


# -- a run

KINDS = ("withhold", "replace", "change", "before", "after", "import")


def read_spec(path):
    spec = json.loads(pathlib.Path(path).read_text(encoding="utf-8"))
    known = {"id", "edits", "repairs", "goals", "copies", "rebuild", "attempt"}
    if not isinstance(spec, dict) or set(spec) - known or not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,40}", str(spec.get("id"))):
        raise Refused(f"a spec has an id (lower-case letters, digits, -) and only these: {sorted(known)}")
    for e in [*(spec.get("edits") or []), *(spec.get("repairs") or [])]:
        kind = [k for k in KINDS if k in e]
        need = {"withhold": set(), "replace": {"with"}, "change": {"find", "put"}, "before": {"text"}, "after": {"text"}, "import": {"into"}}
        if len(kind) != 1 or set(e) != {kind[0]} | need[kind[0]]:
            raise Refused(f"not an edit: {json.dumps(e, ensure_ascii=False)[:200]}")
    if spec.get("copies", "report") not in ("report", "withhold") or spec.get("rebuild", "clients") not in ("clients", "importers"):
        raise Refused("copies: report | withhold; rebuild: clients | importers")
    return spec


def target(base, name):
    i = base.g.find(name)
    if base.g.rows[i]["tier"] != "research":
        raise Refused(f"{base.g.names[i]} belongs to the adopted release, which every workspace shares compiled: it cannot be taken away "
                      "or changed here. Change what uses it, or work on a candidate foundation (candidate.py)")
    if not base.g.rows[i]["line"]:
        raise Refused(f"{base.g.names[i]} has no source lines of its own")
    return i


def plan_of(base, spec):
    """What the edits touch: (targets, withheld, clients, files to rebuild, importers left out)."""
    edits = [*(spec.get("edits") or []), *(spec.get("repairs") or [])]
    touched = {target(base, e[k]) for e in edits for k in ("withhold", "replace", "change") if k in e}
    beside = {target(base, e[k]) for e in edits for k in ("before", "after") if k in e}
    gone = {target(base, e["withhold"]) for e in edits if "withhold" in e}
    copies = {j: how for i in gone for j, how in base.copies(i)}
    if spec.get("copies") == "withhold":
        more = {j for j in copies if base.g.rows[j]["tier"] == "research"}
        gone |= more
        touched |= more
    clients = base.clients(touched)
    into = {e["into"].removeprefix(base.prefix) for e in edits if "import" in e}
    files = {base.rel(i) for i in [*touched, *beside, *clients] if base.g.rows[i]["tier"] == "research"} | into
    edited = {base.rel(i) for i in touched | beside} | into
    graph, _, _ = tree.graph()
    if into - set(graph):
        raise Refused(f"no such file of the tree: {sorted(into - set(graph))}")
    users = collections.defaultdict(set)
    for r, ds in graph.items():
        for d in ds:
            users[d].add(r)
    work, importers = list(edited), set(edited)
    while work:
        for r in users[work.pop()]:
            if r not in importers:
                importers.add(r)
                work.append(r)
    if spec.get("rebuild") == "importers":
        files |= importers
    return {"touched": touched, "gone": gone, "copies": copies, "clients": clients, "files": files, "edited": edited,
            "importers_not_rebuilt": sorted(importers - files)}


def plan_report(base, spec, p):
    rows = tree.read_json(tree.OUT / "STATUS.json")
    need, todo = set(), list(p["files"])
    graph, _, _ = tree.graph()
    while todo:
        r = todo.pop()
        if r not in need:
            need.add(r)
            todo += graph[r]
    known = [rows[r]["secs"] for r in p["files"] if rows.get(r, {}).get("ok")]
    names = base.g.names
    return {"id": spec["id"], "changed": sorted(names[i] for i in p["touched"]), "withheld": sorted(names[i] for i in p["gone"]),
            "other_declarations_with_the_same_content": [{"name": names[j], "how": how, "tier": base.g.rows[j]["tier"],
                                                          "withheld": j in p["gone"]} for j, how in sorted(p["copies"].items())],
            "clients": len(p["clients"]), "direct_clients": sum(1 for d in p["clients"].values() if d == 1),
            "files_to_rebuild": len(p["files"]), "importers_not_rebuilt": len(p["importers_not_rebuilt"]),
            "cost": {"modules_the_baseline_needs": len(need), "already_built_here": sum(1 for r in need if rows.get(r, {}).get("ok")),
                     "seconds_of_lean_for_the_files_once": round(sum(known)) if len(known) == len(p["files"]) else None,
                     "note": "a file is compiled again for each round in which something it holds or imports changed"}}


def ready(files, jobs):
    """The ordinary build and dump of these files and all they import: the baseline."""
    p = subprocess.run([sys.executable, "-I", "-B", str(HERE / "tree.py"), "build", "-j", str(jobs), "--quiet", "--only", *sorted(files)],
                       capture_output=True, text=True, cwd=tree.REPO)
    rows = tree.read_json(tree.OUT / "STATUS.json")
    bad = sorted(r for r in files if not rows.get(r, {}).get("ok"))
    if p.returncode not in (0, 1) or bad:
        raise SystemExit(f"no clean baseline: {bad[:8]} do not compile unchanged. " + (p.stdout + p.stderr).strip()[-800:])
    p = subprocess.run([sys.executable, "-I", "-B", str(HERE / "finder.py"), "dump", "-j", str(min(jobs, 3))], capture_output=True, text=True, cwd=tree.REPO)
    if p.returncode:
        raise SystemExit("the baseline could not be read: " + (p.stdout + p.stderr).strip()[-1500:])
    return rows


def keys_of(base, spec):
    home = D.EDITION / "index" if D.EDITION.is_dir() else tree.INDEX
    return D.bound(base.g, ("intervene.py",), spec=spec, families=[tree.file_sha(p) for p in sorted(pathlib.Path(home).glob("families.*.json"))])


def currency(doc, base):
    """Whether a finished result is still about what is here."""
    moved = D.changed(doc.get("keys") or {}, keys_of(base, doc["spec"]))
    whole = doc.get("record") == tree.digest_obj({k: v for k, v in doc.items() if k != "record"})
    return {"standing": "altered since it was written" if not whole else "stale" if moved else "current", **({"changed": moved} if moved else {})}


class Run:
    def __init__(self, base, spec, plan, jobs=4, room=False, home=None):
        self.base, self.spec, self.plan, self.jobs, self.room = base, spec, plan, jobs, room
        self.dir = pathlib.Path(home) if home else RUNS / spec["id"]
        self.copy = Copy(self.dir / "repo")
        self.files = {}
        self.stub, self.cut, self.tried, self.why, self.commands = {}, {}, {}, {}, []
        self.rounds = 0
        self.keys = keys_of(base, spec)

    def source(self, rel):
        if rel not in self.files:
            self.files[rel] = Source(rel, (tree.ROOT / rel).read_text(encoding="utf-8"), self.base.decls(rel))
        return self.files[rel]

    def of(self, name):
        return self.source(self.base.rel(self.base.g.at[name]))

    def edit(self, e):
        g, base = self.base.g, self.base
        if "import" in e:
            self.source(e["into"].removeprefix(base.prefix)).imports.append(e["import"])
            return
        kind = next(k for k in KINDS if k in e)
        name = g.names[g.find(e[kind])]
        f = self.of(name)
        if kind == "withhold":
            f.ops[name] = ""
        elif kind == "replace":
            f.ops[name] = e["with"].strip("\n")
        elif kind == "change":
            text = f.ops.get(name) or f.own(name)
            if text.count(e["find"]) != 1:
                raise Refused(f"the passage occurs {text.count(e['find'])} times in {name}, not once")
            f.ops[name] = text.replace(e["find"], e["put"])
        else:
            f.beside[name][0 if kind == "before" else 1].append(e["text"].strip("\n"))

    def write(self):
        self.maps = {}
        for rel, f in self.files.items():
            text, self.maps[rel] = f.render()
            to = self.copy.root / rel
            if to.read_text(encoding="utf-8") != text:
                to.write_text(text, encoding="utf-8")

    def save(self):
        """The state between rounds, so that an interrupted run goes on."""
        tree.write_json(self.dir / "STATE.json", {"spec": self.key(), "stub": self.stub, "cut": self.cut, "tried": self.tried, "why": self.why,
                                                  "commands": self.commands, "rounds": self.rounds, "blank": {r: sorted(f.blank) for r, f in self.files.items()},
                                                  "spaces": {r: f.spaces for r, f in self.files.items()}})

    def key(self):
        return tree.digest_obj([self.keys, self.room])

    def begin(self):
        old = tree.read_json(self.dir / "STATE.json")
        if old.get("spec") == self.key() and self.copy.home.is_dir():
            self.stub, self.cut, self.tried, self.why = old["stub"], old["cut"], old["tried"], old["why"]
            self.commands, self.rounds = old["commands"], old["rounds"]
        else:
            old = {}
            shutil.rmtree(self.dir, ignore_errors=True)
            self.dir.mkdir(parents=True)
            self.copy.make()
        for e in [*(self.spec.get("edits") or []), *(self.spec.get("repairs") or [])]:
            self.edit(e)
        for i in self.plan["gone"]:
            name = self.base.g.names[i]
            self.of(name).ops.setdefault(name, "")
        self.changed = {n for f in self.files.values() for n, t in f.ops.items()}
        for name, how in self.stub.items():
            self.stubbed(name, how)
        for name in self.cut:
            self.of(name).ops[name] = ""
        for r, ks in (old.get("blank") or {}).items():
            self.source(r).blank.update(ks)
            self.source(r).spaces = (old.get("spaces") or {}).get(r, [])

    def stubbed(self, name, how):
        f = self.of(name)
        text = f.ops.get(name) or f.own(name)
        end = statement_end(text)
        if end is None:
            return False
        g = self.base.g
        out = {g.names[i] for i in self.plan["gone"]} | set(self.cut)
        defs = {g.names[j] for j, b in g.out[g.at[name]].items() if b & 1 and g.rows[j]["kind"] in ("definition", "abbrev")} - out
        f.ops[name] = text[:end].rstrip() + " := " + (automation(n for n in defs if not n.startswith("_private")) if how == "attempt" else "sorry")
        return True

    def round(self):
        """Build, and answer each failure once.  True when nothing failed."""
        self.write()
        self.rounds += 1
        rows = self.copy.build(self.plan["files"], self.jobs)
        moved = False
        for rel in sorted(rows):
            row = rows[rel]
            if row.get("ok") or row.get("state") == "blocked":
                continue
            errors = [m for m in row.get("messages") or row.get("errors") or [] if m["severity"] == "error"] or row.get("errors") or []
            if rel not in self.files:
                self.source(rel)
                self.maps[rel] = self.files[rel].render()[1]
            f, where = self.files[rel], self.maps[rel]
            by = collections.defaultdict(list)
            for m in errors:
                line = (m.get("pos") or {}).get("line")
                if line is None or line > len(where):
                    raise SystemExit(f"{rel}: an error without a place: {m['data'][:400]}")
                by[where[line - 1]].append(m["data"])
            for what, said in by.items():
                kind, at = what or (None, None)
                if kind == "decl":
                    moved |= self.failed(at, said)
                elif kind == "line":
                    names = {n for s in said for n in re.findall(r"unknown namespace [`']([^`']+)[`']", s)}
                    if names and not self.room and not names <= set(f.spaces):
                        f.spaces += sorted(names - set(f.spaces))
                    else:
                        lines = f.command(at)
                        if set(lines) <= f.blank:
                            raise SystemExit(f"{rel}: line {at + 1} still fails after it was taken out: {said[0][:400]}")
                        f.blank.update(lines)
                        self.commands.append({"file": self.base.prefix + rel, "lines": [lines[0] + 1, lines[-1] + 1],
                                              "command": f.lines[lines[0]][:200], "messages": [s[:600] for s in said[:3]]})
                    moved = True
                else:
                    raise SystemExit(f"{rel}: the Lean this spec adds does not elaborate" + (f" (beside {at})" if at else "") + ": " + said[0][:1500])
        self.save()
        if not moved and any(not r.get("ok") for rel, r in rows.items() if rel in self.plan["files"]):
            bad = {rel: r.get("state") for rel, r in rows.items() if rel in self.plan["files"] and not r.get("ok")}
            raise SystemExit(f"files fail for no reason this program can place: {bad}")
        return not moved

    def failed(self, name, said):
        said = [s[:1500] for s in said[:4]]
        g = self.base.g
        if name in self.changed and name not in self.stub:
            if not self.room:
                raise SystemExit(f"{name} does not elaborate as this spec changes it: " + said[0])
        theorem = g.rows[g.at[name]]["kind"] == "theorem"
        if not self.room and theorem and name not in self.stub:
            self.why[name] = said
            self.stub[name] = "attempt" if self.spec.get("attempt") else "sorry"
            if self.stubbed(name, self.stub[name]):
                return True
        elif self.stub.get(name) == "attempt":
            self.tried[name] = "not closed"
            self.stub[name] = "sorry"
            f = self.of(name)
            f.ops.pop(name)
            self.stubbed(name, "sorry")
            return True
        self.stub.pop(name, None)
        self.why.setdefault(name, said)
        self.cut[name] = said
        self.of(name).ops[name] = ""
        return True

    def go(self, most=60):
        self.begin()
        t0 = time.time()
        while not self.round():
            print(f"round {self.rounds}: {len(self.stub)} proofs and {len(self.cut)} declarations out, {round(time.time() - t0)} s", file=sys.stderr, flush=True)
            if self.rounds >= most:
                raise SystemExit(f"not settled after {most} rounds; `run` again goes on")
        for name, how in list(self.stub.items()):
            if how == "attempt":
                self.tried[name] = "closed"


def compare(run):
    """What became of every client, from the two dumps."""
    base, plan = run.base, run.plan
    before = D.from_dump(tree.DATA / "dump")
    run.copy.tool("finder.py", "dump", "-j", min(run.jobs, 3))
    after = D.from_dump(run.copy.data / "dump")
    g = base.g
    refs = lambda x, i: {x.names[j] for j in x.out[i]}          # noqa: E731
    stubs = {n for n, how in run.stub.items() if how == "sorry"}
    rest = collections.defaultdict(set)
    down = after.view(reverse=True)
    for n in stubs:
        if n in after.at:
            for j in D.reach(down, [after.at[n]]):
                if after.names[j] != n:
                    rest[after.names[j]].add(n)
    out, files = [], plan["files"]
    names = {g.names[i]: d for i, d in plan["clients"].items()}
    names.update({n: names.get(n, 0) for n in [*run.stub, *run.cut] if n not in names})
    names.update({n: 0 for n in run.changed if n not in names and run.of(n).ops[n]})
    for n in sorted(names, key=lambda n: (names[n], n)):
        i, r = g.at[n], g.rows[g.at[n]]
        row = {"name": n, "kind": r["kind"], "file": r["file"], "distance": names[n]}
        if n in {g.names[k] for k in plan["gone"]}:
            continue
        if base.rel(i) not in files:
            row["state"] = "not rebuilt"
        elif n in run.cut:
            row.update(state="unstated", messages=run.cut[n])
        elif n in run.stub:
            row.update(state="broken" if n in stubs else "closed", messages=run.why[n], **({"automation": run.tried[n]} if n in run.tried else {}))
        elif n not in after.at:
            raise SystemExit(f"{n} should be in the copy and is not: a defect of this program")
        else:
            row["state"] = "kept"
        if n in after.at and n in before.at and row["state"] != "not rebuilt":
            a, b = before.at[n], after.at[n]
            same = before.rows[a]["digest"] == after.rows[b]["digest"]
            if n in run.changed:
                row["state"] = "changed by the spec" if row["state"] == "kept" else row["state"]
            elif not same:
                row["restated"] = True
                if row["state"] == "kept":
                    row["state"] = "restated"
            if row["state"] in ("kept", "restated", "closed") and refs(before, a) != refs(after, b):
                row["rerouted"] = {"now": sorted(refs(after, b) - refs(before, a)), "no_longer": sorted(refs(before, a) - refs(after, b))}
            row["size"] = {"before": before.rows[a]["size"], "after": after.rows[b]["size"]}
        if rest.get(n):
            row["given"] = sorted(rest[n])
        out.append(row)
    return before, after, out


def guards(run, before, after, rows):
    base = run.base
    gone = {base.g.names[i] for i in run.plan["gone"]}
    present = sorted(gone & set(after.at))
    if present:
        raise SystemExit(f"withheld declarations are still in the copy's modules: {present[:5]}")
    digest = {before.rows[before.at[n]]["digest"]: n for n in gone | {n for n in run.changed if n in before.at} if n in before.at}
    copies = []
    for i, r in enumerate(after.rows):
        if r["digest"] in digest and after.names[i] not in run.changed:
            copies.append({"name": after.names[i], "same_content_as": digest[r["digest"]], "tier": r["tier"],
                           "used_by_clients": sorted(after.names[j] for j in after.into[i] if after.names[j] in {x["name"] for x in rows})[:20]})
    known = {base.g.names[j]: how for j, how in run.plan["copies"].items() if base.g.names[j] in after.at}
    for n, how in sorted(known.items()):
        if n not in {c["name"] for c in copies}:
            copies.append({"name": n, "how": how, "tier": after.rows[after.at[n]]["tier"],
                           "used_by_clients": sorted(after.names[j] for j in after.into[after.at[n]] if after.names[j] in {x["name"] for x in rows})[:20]})
    odd = {}
    want = {r["name"] for r in rows if r["state"] in ("kept", "restated", "closed")}
    for name, axioms in axioms_of(run.copy.data / "dump", want).items():
        extra = set(axioms) - STANDARD - {"sorryAx"}
        given = next((r.get("given") for r in rows if r["name"] == name), None)
        if extra or "sorryAx" in axioms and not given:
            odd[name] = sorted(axioms)
    return {"withheld_absent_from_the_copy": True, "alternatives": copies,
            "kept_with_unexpected_axioms": odd, "importers_without_a_known_client_not_rebuilt": len(run.plan["importers_not_rebuilt"]),
            "other_commands_taken_out": run.commands}


def axioms_of(dump, names):
    out = {}
    for u in tree.read_json(pathlib.Path(dump) / "INDEX.json")["units"].values():
        if u["state"] == "ok" and u["tier"] == "research":
            with (pathlib.Path(dump) / u["dump"]).open(encoding="utf-8") as fh:
                for line in fh:
                    d = json.loads(line)
                    if d["name"] in names:
                        out[d["name"]] = d.get("axioms") or []
    return out


def verdict(goals, rows, base):
    by = {r["name"]: r for r in rows}
    out = {}
    for name in goals or ():
        n = base.g.names[base.g.find(name)]
        r = by.get(n)
        out[n] = ("untouched: it does not depend on what was changed" if r is None else
                  "met" if r["state"] in ("kept", "closed") and not r.get("given") else
                  "met if the broken theorems it rests on are repaired" if r["state"] in ("kept", "closed") else
                  "not met: " + r["state"])
    return out


def run_spec(spec, jobs, control=False, where=None, base=None):
    base = base or Base(where)
    plan = plan_of(base, spec)
    if control:                                                 # the same files, with a comment added and nothing else
        spec = {"id": (spec["id"] + "-control")[:41], "edits": []}
        plan = {**plan, "touched": set(), "gone": set(), "copies": {}}
    t0 = time.time()
    ready(plan["files"], jobs)
    t1 = time.time()
    run = Run(base, spec, plan, jobs)
    if control:
        shutil.rmtree(run.dir, ignore_errors=True)
        run.edit = lambda e: None
        for rel in plan["files"]:
            run.source(rel).lines.append("-- rebuilt")
    run.go()
    before, after, rows = compare(run)
    states = dict(collections.Counter(r["state"] for r in rows))
    res = {"schema": SCHEMA, "id": spec["id"], "of": D.identity(base.g), "keys": run.keys, "spec": spec,
           "coverage": coverage_of(base, plan, rows), "command": ["intervene.py", "replay", spec["id"]], "states": states, "goals": verdict(spec.get("goals"), rows, base),
           "guards": guards(run, before, after, rows), "rounds": run.rounds,
           "secs": {"baseline": round(t1 - t0), "copy": round(time.time() - t1)}}
    if control:
        moved = [r for r in rows if r["state"] != "kept" or r.get("rerouted")]
        res["control"] = {"clients": len(rows), "differences": len(moved), "named": moved[:10]}
    by = {k: [r["name"] for r in rows if r["state"] == k][:40] for k in states}
    res["named"] = by
    res["rerouted"] = [r["name"] for r in rows if r.get("rerouted")][:40]
    res["result"] = tree.digest_obj([{k: v for k, v in r.items() if k != "messages"} for r in rows])[:32]
    if keys_of(base, spec) != run.keys:
        raise SystemExit("the Lean files, the build or the programs changed while this ran: run it again")
    full = {**res, "clients": rows}
    full["record"] = res["record"] = tree.digest_obj(json.loads(json.dumps(full)))
    tree.write_json(run.dir / "RESULT.json", full)
    return {**res, "all_clients": f"intervene.py show {spec['id']}"}


def coverage_of(base, plan, rows):
    """What this run did not observe."""
    missing = [f"{len(plan['importers_not_rebuilt'])} files import an edited one, hold no known client and were not rebuilt"] if plan["importers_not_rebuilt"] else []
    left = sum(1 for r in rows if r["state"] == "not rebuilt")
    missing += [f"{left} known clients were not rebuilt"] if left else []
    ok, why = D.standing(base.g)
    return {"state": "partial" if missing or not ok else "complete", "not_observed": missing + why}


def finished(name):
    try:
        doc = tree.read_json(RUNS / name / "RESULT.json") if re.fullmatch(r"[a-z0-9][a-z0-9-]{0,40}", name) else {}
    except ValueError:
        raise Refused(f"the result of {name} is not whole: run it again") from None
    if not doc:
        raise Refused(f"no finished run {name}")
    return doc


def replay(name, jobs, where=None):
    doc = finished(name)
    base = Base(where)
    now = currency(doc, base)
    if name.endswith("-control"):
        raise Refused("replay the run itself, and use `control` for its control")
    spec = {**doc["spec"], "id": name[:34] + "-replay"}
    shutil.rmtree(RUNS / spec["id"], ignore_errors=True)
    try:
        got = run_spec(spec, jobs, base=base)
    except SystemExit as e:
        return {"id": name, **now, "outcome": "could not run", "why": str(e)[:1500]}
    was, new = {r["name"]: r for r in doc["clients"]}, {r["name"]: r for r in finished(spec["id"])["clients"]}
    differ = sorted(n for n in was.keys() | new.keys() if {k: v for k, v in was.get(n, {}).items() if k != "messages"} != {k: v for k, v in new.get(n, {}).items() if k != "messages"})
    return {"id": name, **now, "outcome": "reproduced" if got["result"] == doc["result"] else "not reproduced", "result": {"was": doc["result"], "now": got["result"]},
            **({"clients_that_differ": differ[:40]} if differ else {})}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    for name in ("plan", "run", "control"):
        p = sub.add_parser(name)
        p.add_argument("spec")
        p.add_argument("-j", type=int, default=4)
        p.add_argument("--from", dest="where")
    p = sub.add_parser("replay")
    p.add_argument("id")
    p.add_argument("-j", type=int, default=4)
    p.add_argument("--from", dest="where")
    p = sub.add_parser("show")
    p.add_argument("id")
    p.add_argument("--from", dest="where")
    p.add_argument("--state")
    p.add_argument("--name")
    p.add_argument("--offset", type=int, default=0)
    p.add_argument("--limit", type=int, default=20)
    p = sub.add_parser("drop")
    p.add_argument("id")
    a = ap.parse_args(argv)
    if a.cmd == "plan":
        spec = read_spec(a.spec)
        base = Base(a.where)
        res = {"schema": SCHEMA, "of": D.identity(base.g), **plan_report(base, spec, plan_of(base, spec))}
    elif a.cmd in ("run", "control"):
        res = run_spec(read_spec(a.spec), a.j, a.cmd == "control", a.where)
    elif a.cmd == "replay":
        res = replay(a.id, a.j, a.where)
    elif a.cmd == "show":
        doc = finished(a.id)
        rows = [r for r in doc["clients"] if (not a.state or r["state"] == a.state) and (not a.name or a.name in r["name"])]
        hi = a.offset + a.limit
        res = {"id": a.id, **currency(doc, Base(a.where)), "coverage": doc["coverage"], "result": doc["result"], "count": len(rows), "next_offset": hi if hi < len(rows) else None, "clients": rows[a.offset:hi]}
    else:
        if not re.fullmatch(r"[a-z0-9][a-z0-9-]{0,40}", a.id) or not (RUNS / a.id).is_dir():
            raise Refused(f"no run {a.id}")
        shutil.rmtree(RUNS / a.id)
        res = {"dropped": a.id}
    print(json.dumps(res, indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
