#!/usr/bin/env python3
"""One coherent edition of everything generated from the corpus.

    refresh.py build --out DIR --source-revision SHA [-j N] [--foundation-build ID]
                        build the tree, then make every stage below from that one build and dump; writes DIR
    refresh.py key      the identity of what an edition would be made from here (JSON): sources, code, settings

DIR then holds one subdirectory per artifact and EDITION.json, which is written last:

    index/       families, standings and coverage (index.py; read by `existing`)
    population/  one row per declaration with its statement tree (population.py; pattern and related search, sweep)
    facts/       one row per written declaration: digests, references, status, roles, open statements (facts.py)
    resolver/    each declaration by its name and by its digests, for what cites one (resolver.py)
    views/       the landscape and one page per development, rendered from the facts (views.py)
    incidence/   every compiled constant with the constants it names, by role, nothing folded (incidence.py)
    graph/       every declaration with its references both ways, a file for each module (graph.py; the Atlas and the Explorer read it)
    leads/       what an Architect or a Lexicographer might look at first (leads.py)
    reasoning/   what proofs establish on the way, and what Lean's kernel made of each proposed reuse (reasoning.py)
    reader/      this code and the key of the compiled reader (`tool/`): what a Lean check uses to look up what it accepted, and
                 what brings a workspace up to this corpus (sync.py)

Where the adopted release holds the corpus of a commit, that commit's sources (`--adopted`) are read first, by the same
code on the same build, for `comparison/` to give the mathematics in development a number over it.

EDITION.json names the source revision and foundation build, and for each stage the digests of the code and settings
that made it, the digest of what it read, its time and whether an earlier result was reused.  Nothing in DIR is an
edition until EDITION.json is there, so a run that stops leaves nothing a server could serve by mistake.

The scratch directory (`CASCADE_CONSOLIDATION_DATA`) is kept between runs: the tree build and the dump redo only what
changed, and a later stage is redone only when its own inputs, code or settings changed.  No model is called and
nothing in the checkout is written.  The corpus Loogle index is made beside this by `loogle_corpus.py` from the same
build (CascadeServer/sbin/cascade-corpus-refresh runs both)."""
import argparse
import json
import pathlib
import re
import shutil
import subprocess
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import assess  # noqa: E402
import tree  # noqa: E402

SCHEMA = "CASCADE-CORPUS-EDITION-1"
DATA = tree.DATA
REPO = tree.REPO
TRACE = "CascadeLab/cascadelab/directory/DeclTrace.body.lean"
TOOLS = "CascadeMemory/consolidation/"
FACTS = ("facts.jsonl", "wanted.json", "headers.json", "FACTS.json")
LISTS = ("settings.json", "negative_controls.json")

# stage -> (the code that makes it, the settings and committed records it reads, the stages it reads)
STAGES = {
    "adopted": (["compare.py", "families.py", "finder.py", "Dump.lean", "tree.py"], ["settings.json"], []),
    "tree": (["tree.py"], ["settings.json"], []),
    "dump": (["finder.py", "Dump.lean", "tree.py"], ["settings.json"], ["tree"]),
    "incidence": (["incidence.py", "families.py", "tree.py"], [], ["dump"]),
    "families": (["families.py", "equivalences.py", "finder.py"], ["settings.json"], ["dump"]),
    "index": (["index.py", "families.py", "equivalences.py", "migrate.py", "finder.py", "tree.py"],
              ["settings.json", "withheld.json"], ["families"]),
    "population": (["population.py", "/" + TRACE], list(LISTS), ["dump"]),
    "facts": (["facts.py", "Status.lean", "families.py", "population.py", "/" + TRACE], list(LISTS), ["dump"]),
    "resolver": (["resolver.py"], [], ["facts"]),
    "views": (["views.py"], ["views.json"], ["facts"]),
    "graph": (["graph.py", "dependencies.py", "incidence.py", "families.py", "finder.py", "tree.py", "views.py"], ["settings.json"], ["dump", "facts"]),
    "leads": (["leads.py", "integrity.py", "/CascadeServer/research/commission_labels.py"],
              ["integrity.json", "/ci/commission-labels.json"], ["dump", "index", "facts"]),
    "reasoning": (["reasoning.py", "Reasoning.lean", "finder.py", "population.py", "tree.py"], ["settings.json"], ["tree"]),
    "comparison": (["assess.py", "compare.py", "resolver.py", "families.py"], ["integrity.json", "settings.json"], ["dump"]),
}
SPARED = ("adopted", "reasoning", "graph", "incidence")       # an edition is made without one of these if it fails, and says so


def path_of(name):
    return REPO / name[1:] if name.startswith("/") else HERE / name


def digest_path(path):
    """A file's SHA-256, or one digest over a directory's files (names and contents); None when it is absent."""
    if path.is_file():
        return tree.file_sha(path)
    if path.is_dir():
        return tree.digest_obj([[p.relative_to(path).as_posix(), tree.file_sha(p)]
                                for p in sorted(path.rglob("*")) if p.is_file() and "__pycache__" not in p.parts])
    return None


def made_by(stage):
    code, config, _ = STAGES[stage]
    return {"code": {n.lstrip("/"): digest_path(path_of(n)) for n in code},
            "config": {n: digest_path(path_of(n)) for n in config}}


def sources():
    """One digest of every Lean file a build reads here: the tree and the material outside it that it compiles."""
    import finder
    rows = [[tree.TREE_PREFIX + r, tree.file_sha(tree.ROOT / r)] for r in tree.files()]
    rows += [[r, tree.file_sha(REPO / r)] for r in finder.maintained_files()]
    return tree.digest_obj(sorted(rows))


def key():
    """What an edition made here depends on, without building anything."""
    parts = {"sources": sources(), "stages": {s: made_by(s) for s in STAGES}}
    return {**parts, "digest": tree.digest_obj(parts)}


class Failed(SystemExit):
    pass


def run(tool, *args, ok_codes=(0,), log=print):
    """One tool of this directory as its own process, its output to the log; raises on another exit code."""
    p = subprocess.run([sys.executable, "-I", "-B", str(HERE / tool), *map(str, args)], text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, cwd=REPO)
    for line in p.stdout.splitlines()[-12:]:
        log(f"  {line[:300]}")
    if p.returncode not in ok_codes:
        raise Failed(f"{tool} {args[0] if args else ''} failed (exit {p.returncode}): " + p.stdout.strip()[-1500:])
    return p.stdout


DATED = ("POPULATION.json", "META.json")          # records that say when they were made


def output_digest(stage, paths):
    """A digest of what a stage made, leaving out when: two regenerations of one revision agree on it, wherever and
    whenever they ran.  A record of any other kind must hold no time and no path of the machine."""
    def sha(p):
        if p.is_file() and p.name in DATED:
            return tree.digest_obj({k: v for k, v in tree.read_json(p).items() if k != "generated_at"})
        if p.is_dir():
            return tree.digest_obj([[q.relative_to(p).as_posix(), sha(q)] for q in sorted(p.rglob("*"))
                                    if q.is_file() and "__pycache__" not in q.parts])
        return digest_path(p)
    return tree.digest_obj([[p.name, sha(p)] for p in paths])


def not_the_sources(status, root=tree.ROOT):
    """Files whose failure says nothing about the Lean in them: the foundation or Mathlib they import is not there,
    or the compiler was stopped (time, memory). An edition made from such a build would quietly be missing them."""
    _, external, _ = tree.graph(root)
    absent = re.compile(r"of module (\S+) does not exist|unknown module prefix '([^']+)'")
    bad = {}
    for rel, row in status.items():
        if row.get("ok") or row.get("state") in ("blocked", "cycle"):
            continue
        text = " ".join(m.get("data", "") for m in row.get("errors") or [])
        m = absent.search(text)
        name = m and (m.group(1) or m.group(2))
        if name and any(x == name or x.startswith(name + ".") for x in external.get(rel, ())):
            bad[rel] = f"{name} is not installed"
        elif row.get("exit") not in (0, 1):
            bad[rel] = f"the compiler was stopped (exit {row.get('exit')})"
    return bad


def whole(root=tree.ROOT):
    """Stop unless the tree under `root` was compiled as far as its own text allows."""
    bad = not_the_sources(tree.read_json(tree.OUT / "STATUS.json"), root)
    if bad:
        raise Failed(f"{len(bad)} files could not be compiled for a reason outside their sources: "
                     + "; ".join(f"{r}: {w}" for r, w in sorted(bad.items())[:5]))


def copy_tools(to):
    to.mkdir(parents=True)
    for p in HERE.iterdir():
        if p.suffix in (".py", ".lean", ".json"):
            shutil.copyfile(p, to / p.name)


def named(stage, revision, previous=None, edition=None, foundation_build=None, held=None):
    """What a stage is told beside its inputs.  The index and the population name the revision they were made at, so a new
    revision writes them again; a comparison is with these readings, over this release, and with no others."""
    if stage == "adopted":
        return {"revision": held, "build": foundation_build}
    if stage not in ("index", "population", "comparison"):
        return {}
    return {"revision": revision, **({"previous": digest_path(pathlib.Path(previous) / "reading.json.gz") if previous else None,
                                      "edition": digest_path(pathlib.Path(edition)) if edition else None,
                                      "release": digest_path(REPO / "VERSIONS.json"), "build": foundation_build} if stage == "comparison" else {})}


def build(out, revision, jobs=3, foundation_build=None, log=lambda *a: print(*a, flush=True), stop_after=None,
          previous=None, adopted=None):
    out = pathlib.Path(out).resolve()
    if (out / "EDITION.json").exists():
        raise SystemExit(f"{out} already holds an edition; build into a new directory")
    if out.exists():
        shutil.rmtree(out)
    out.mkdir(parents=True)
    memo_path = DATA / "refresh" / "STAGES.json"
    memo_path.parent.mkdir(parents=True, exist_ok=True)
    memo = tree.read_json(memo_path)
    index_tmp, pop_dir = DATA / "refresh" / "index", DATA / "population"
    facts_dir, views_dir = DATA / "facts", DATA / "views"
    graph_dir = DATA / "graph"
    incidence_dir = DATA / "incidence" / "out"
    resolver = DATA / "resolver" / "resolver.json"
    leads = DATA / "leads" / "leads.json"
    comparison = DATA / "comparison"
    reading, edition = DATA / "adopted" / "reading.json.gz", None
    held = assess.edition_held(REPO) if adopted else None
    reasoning = [DATA / "reasoning" / "out" / n for n in ("leads.json", "more.json", "uses.json")]
    results = {"tree": [tree.OUT / "BUILD.json"], "dump": [DATA / "dump" / "INDEX.json"], "incidence": [incidence_dir],
               "families": [DATA / "families" / "families.json"],
               "index": [index_tmp],
               "population": [pop_dir / "structure.jsonl", pop_dir / "POPULATION.json"],
               "facts": [facts_dir / n for n in FACTS], "resolver": [resolver], "views": [views_dir], "graph": [graph_dir], "leads": [leads],
               "reasoning": reasoning, "comparison": [comparison], "adopted": [reading]}

    def read_adopted():
        reading.parent.mkdir(exist_ok=True)
        run("assess.py", "read", "--root", adopted, "--revision", held, "--out", reading, "-j", jobs, log=log)
        whole(pathlib.Path(adopted).resolve() / tree.SETTINGS["tree_root"])

    def build_index():
        shutil.rmtree(index_tmp, ignore_errors=True)
        run("index.py", "build", "--source-revision", revision, "--out", index_tmp, log=log)
        run("index.py", "check", "--index", index_tmp, log=log)

    def build_graph():
        run("graph.py", "build", "--facts", facts_dir, "--from", "dump", "--out", graph_dir, log=log)
        run("graph.py", "check", graph_dir, log=log)

    def build_incidence():                              # it keeps each unit's file by the unit's key, and reads only the new ones
        run("incidence.py", "build", "--dump", DATA / "dump", "--out", incidence_dir, "--kept", DATA / "incidence" / "kept", log=log)
        run("incidence.py", "check", incidence_dir, log=log)

    def compare():
        shutil.rmtree(comparison, ignore_errors=True)
        run("assess.py", "published", "--dump", DATA / "dump", "--out", comparison, "--revision", revision,
            *(["--previous", previous] if previous else []), *(["--edition", edition] if edition else []),
            *(["--foundation-build", foundation_build] if foundation_build else []), log=log)

    # a file of the tree that does not compile is left out and named, so tree.py's own exit code is not a failure
    # of the refresh; an unfinished build has no complete receipt and the dump refuses it
    todo = {"tree": lambda: run("tree.py", "build", "-j", jobs, "--quiet", ok_codes=(0, 1), log=log),
            "dump": lambda: run("finder.py", "dump", "-j", min(jobs, 3), log=log),
            "incidence": build_incidence,
            "families": lambda: run("finder.py", "families", log=log),
            "index": build_index,
            "population": lambda: run("population.py", "build", "--no-foundation", log=log),
            "facts": lambda: run("facts.py", "build", log=log),
            "resolver": lambda: run("resolver.py", "build", "--facts", facts_dir, "--out", resolver, log=log),
            "views": lambda: run("views.py", "build", "--facts", facts_dir, "--out", views_dir, log=log),
            "graph": build_graph,
            "leads": lambda: run("leads.py", "build", "--index", index_tmp, "--facts", facts_dir, "--out", leads, log=log),
            "reasoning": lambda: run("reasoning.py", "build", log=log),
            "comparison": compare, "adopted": read_adopted}
    stages, outputs = {}, {}
    began = time.time()
    for stage, (_, _, reads) in STAGES.items():
        if stage == "adopted" and not held:
            continue
        t0 = time.time()
        by = made_by(stage)
        inputs = {r: outputs[r] for r in reads}
        want = tree.digest_obj([by, inputs, named(stage, revision, previous, edition, foundation_build, held)])
        old = memo.get(stage) or {}
        reuse = (stage not in ("tree", "dump")              # these two decide file by file what to redo
                 and old.get("want") == want and all(p.exists() for p in results[stage])
                 and old.get("output") == output_digest(stage, results[stage]))
        if not reuse:
            log(f"{stage}: running")
            try:
                todo[stage]()
            except Failed as e:
                if stage not in SPARED:
                    raise
                stages[stage] = {**by, "inputs": inputs, "failed": str(e)[-1500:], "secs": round(time.time() - t0, 1)}
                memo.pop(stage, None)
                log(f"{stage}: failed, and the edition is made without it")
                continue
        if stage == "tree":
            whole()
        if stage == "adopted":
            edition = reading
        # A hit already verified these bytes against the recorded digest above.
        outputs[stage] = old["output"] if reuse else output_digest(stage, results[stage])
        memo[stage] = {"want": want, "output": outputs[stage]}
        tree.write_json(memo_path, memo)
        stages[stage] = {**by, "inputs": inputs, "output": outputs[stage], "secs": round(time.time() - t0, 1),
                         "reused": reuse}
        log(f"{stage}: {'reused' if reuse else 'done'} in {stages[stage]['secs']}s")
        if stage == stop_after:
            return None
    status = tree.read_json(tree.OUT / "STATUS.json")
    dump = tree.read_json(DATA / "dump" / "INDEX.json")
    pop = tree.read_json(pop_dir / "POPULATION.json")
    shutil.copytree(index_tmp, out / "index")
    (out / "population").mkdir()
    for name in ("POPULATION.json", "structure.jsonl"):
        shutil.copyfile(pop_dir / name, out / "population" / name)
    (out / "facts").mkdir()
    for name in FACTS:
        shutil.copyfile(facts_dir / name, out / "facts" / name)
    (out / "resolver").mkdir()
    shutil.copyfile(resolver, out / "resolver" / "resolver.json")
    shutil.copytree(views_dir, out / "views")
    if "failed" not in stages["graph"]:
        shutil.copytree(graph_dir, out / "graph")
    if "failed" not in stages["incidence"]:
        shutil.copytree(incidence_dir, out / "incidence")
    (out / "leads").mkdir()
    shutil.copyfile(leads, out / "leads" / "leads.json")
    shutil.copytree(comparison, out / "comparison")
    if "failed" not in stages["reasoning"]:
        (out / "reasoning").mkdir()
        for p in reasoning:
            shutil.copyfile(p, out / "reasoning" / p.name)
    # what a finished check needs to look its declarations up here (`existing.py compiled`): the code that made the
    # digests, and the compiled reader, whose key the server uses to keep one copy for all editions
    copy_tools(out / "reader" / TOOLS)
    if (REPO / "VERSIONS.json").is_file():
        shutil.copyfile(REPO / "VERSIONS.json", out / "reader" / "VERSIONS.json")
    (out / "reader" / "TOOL").write_text(dump["tool"] + "\n")
    shutil.copytree(DATA / "tool" / dump["tool"], out / "tool" / dump["tool"], ignore=shutil.ignore_patterns("Dump.*"))
    if foundation_build:                                    # the server's own name of the build read
        pop["foundation"] = foundation_build
        meta = tree.read_json(out / "index" / "META.json")  # so a workspace on that build can be answered from it
        meta["source"]["foundation_build"] = foundation_build
        tree.write_json(out / "index" / "META.json", meta)
    pop["revision"] = revision
    tree.write_json(out / "population" / "POPULATION.json", pop)
    doc = {"schema": SCHEMA, "revision": revision, "tree_root": tree.SETTINGS["tree_root"],
           "foundation_build": foundation_build or dump["foundation"], "foundation": dump["foundation"],
           "lean": dump["lean"], "built_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
           "secs": round(time.time() - began, 1), "sources": sources(), "stages": stages,
           # equal for two regenerations of one revision with the same tools and foundation, from any checkout
           "outputs": tree.digest_obj(outputs),
           "coverage": {"files": len(status), "compiled": sum(1 for r in status.values() if r.get("ok")),
                        "not_compiled": sorted(r for r, row in status.items() if not row.get("ok")),
                        "left_out": pop["coverage"]["left_out_count"], "population_units": pop["coverage"]["units"],
                        "population_records": pop["structure"]["records"]}}
    tree.write_json(out / "EDITION.json", doc)
    log(json.dumps({"edition": str(out), "secs": doc["secs"], "coverage": {k: v for k, v in doc["coverage"].items()
                                                                          if k != "not_compiled"}}))
    return doc


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    b = sub.add_parser("build")
    b.add_argument("--out", required=True)
    b.add_argument("--source-revision", required=True, help="the full commit the sources are at")
    b.add_argument("--previous", help="the comparison/ of the edition served now, to compare this one with")
    b.add_argument("--adopted", help="the sources at the commit whose corpus the adopted release holds, where it holds one")
    b.add_argument("--foundation-build", help="the server's name of the foundation build")
    b.add_argument("-j", type=int, default=3)
    b.add_argument("--stop-after", choices=list(STAGES), help="stop after this stage, writing no edition")
    sub.add_parser("key")
    a = ap.parse_args(argv)
    if a.cmd == "key":
        print(json.dumps(key(), indent=1, sort_keys=True))
        return 0
    if not re.fullmatch(r"[0-9a-f]{40}", a.source_revision):
        raise SystemExit("--source-revision takes a full 40-character commit")
    build(a.out, a.source_revision, a.j, a.foundation_build, stop_after=a.stop_after, previous=a.previous, adopted=a.adopted)
    return 0


if __name__ == "__main__":
    sys.exit(main())
