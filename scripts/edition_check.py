#!/usr/bin/env python3
"""Whether a packaged candidate edition holds what it says it was made from.

    edition_check.py DIR [--repo CHECKOUT] [--read-only]      exit 0 it does, 1 it does not, 2 it could not be checked

DIR is what `releases.py candidate` wrote, or a checkout of the branch it was committed to. This file shares no code with the
packager and takes nothing from the working tree: every pin in NATIVE/EDITION.json is followed to the objects of the
commit it names in CHECKOUT (this repository), and each file of DIR is accounted for by the adopted archive, by the corpus
of that commit, or by one of the files the packager writes (WRITTEN). What those say is decided by running that commit's
own packager in a fresh clone and comparing the bytes, so this executes that commit's code. `--read-only` runs nothing: it
still finds what is wrong with everything else, and never answers that the candidate holds.

`established` lists what was checked. `not_established` always says what no reading of sources can: that it builds, the
class of any declaration, its axioms, its evaluation or its kernel check. Those are results about a build of these exact
sources: `native_manifest_sha256` is what they have to name.
"""
import argparse
import functools
import hashlib
import json
import re
import subprocess
import sys
import tempfile
import zipfile
from io import BytesIO
from pathlib import Path, PurePosixPath

WRITTEN = {"EDITION.json", "LEAN/CorpusAudit.lean", "LEAN/lakefile.toml", "BOOK/SOURCES.sha256"}         # beside NATIVE_MANIFEST.sha256
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.«»'-]+)", re.M)
UPSTREAM = {"Init", "Std", "Lean", "Lake", "Mathlib", "Batteries", "Aesop", "Qq", "ProofWidgets", "Plausible", "ImportGraph", "LeanSearchClient", "Cli"}
LATER = ["that it builds", "the class of any declaration (M0-M3) and the number", "axioms, computability and evaluation", "the kernel check",
         "that it is adopted, or should be"]


class Unchecked(Exception):
    """Something needed for the check is not here."""


def sha(b):
    return hashlib.sha256(b).hexdigest()


def git(repo, *args, text=True, data=None):
    p = subprocess.run(["git", "-C", str(repo), *args], capture_output=True, input=data)
    if p.returncode:
        raise Unchecked(f"git {args[0]}: {p.stderr.decode(errors='replace').strip()[-300:]}")
    return p.stdout.decode() if text else p.stdout


@functools.cache
def held(repo, commit, p):
    """A file of a commit, which never changes."""
    return git(repo, "cat-file", "blob", f"{commit}:{p}", text=False)


def blobs(repo, commit, under=""):
    """{path: blob id} of the plain files of a commit."""
    rows = (r.split("\t", 1) for r in git(repo, "ls-tree", "-r", "-z", commit, "--", *([under] if under else [])).split("\0") if r)
    return {p: meta.split()[2] for meta, p in rows if meta.split()[0] in ("100644", "100755")}


def blob_id(b):
    return hashlib.sha1(b"blob %d\0" % len(b) + b).hexdigest()


def imports(text):
    """What a module imports: read from its header, without its comments."""
    text = re.sub(r"/-.*?-/", " ", text, flags=re.S)
    return {m.replace("«", "").replace("»", "") for m in IMPORT.findall(re.sub(r"--.*", "", text))}


def few(xs, n=5):
    xs = sorted(xs)
    return ", ".join(xs[:n]) + (f" and {len(xs) - n} more" if len(xs) > n else "")


def check(where, repo, again=True):
    native, bad, good = where / "NATIVE", [], []

    def hold(ok, what, why):
        (good if ok else bad).append(what if ok else why)
    links = [p.relative_to(where).as_posix() for p in where.rglob("*") if p.is_symlink() and ".git" not in p.relative_to(where).parts]
    hold(not links, "it holds no link", f"links: {few(links)}")
    try:
        doc = json.loads((native / "EDITION.json").read_text())
        listed = dict(reversed(r.split("  ./", 1)) for r in (where / "NATIVE_MANIFEST.sha256").read_text().splitlines())
        commit, over = doc["corpus"]["commit"], doc["over"]
        if doc["schema"] != "CASCADE-EDITION-1" or not re.fullmatch(r"[0-9a-f]{40}", commit):
            raise ValueError
    except (OSError, ValueError, KeyError, TypeError) as e:
        return {"holds": False, "problems": [f"no candidate edition: {type(e).__name__}: {e}"], "established": [], "not_established": LATER}
    files = {p.relative_to(native).as_posix(): p for p in native.rglob("*") if p.is_file() and not p.is_symlink()}
    data = {n: p.read_bytes() for n, p in files.items()}
    wrong = [n for n in listed.keys() & data.keys() if listed[n] != sha(data[n])]
    hold(not wrong and listed.keys() == data.keys(), "the manifest lists every file at its digest",
         f"the manifest and the files differ: {few([*wrong, *(listed.keys() ^ data.keys())])}")
    # the commit, and what its registry says of the adopted release, its toolchain and the instruments
    if git(repo, "cat-file", "-t", commit).strip() != "commit":
        raise Unchecked(f"{commit} is no commit here")
    show = functools.partial(held, str(repo), commit)
    v = json.loads(show("VERSIONS.json"))
    release = v["cascade"]["releases"][over]
    found = v["foundations"][release["source"]]
    build = v["cascade"]["builds"][release["ordinary_build"]]
    tool = v["toolchains"][build["toolchain"]]
    said, made = doc["adopted"], doc["made_with"]
    beside = {p.name: p for p in where.iterdir() if p.name not in ("NATIVE", "NATIVE_MANIFEST.sha256", ".git")}
    # a published candidate stands over the adopted release's commit. Its front page may say more: Lean never reads it, no
    # manifest covers it, and the answer names it
    old = blobs(where, found["source_commit"]) if beside and (where / ".git").exists() else {}
    other = [n for n, p in beside.items() if not p.is_file() or old.get(n) != blob_id(p.read_bytes())]
    page = [n for n in other if n == "README.md" and beside[n].is_file() and n in old]
    odd = [n for n in other if n not in page]
    hold(not odd, "beside NATIVE stands nothing but what the adopted release's commit has there", f"beside NATIVE, of unknown origin: {few(odd)}")
    hold(over == v["cascade"]["active_release"], "it stands over the release adopted at that commit", f"it stands over {over}, not over the release adopted at its commit")
    hold(all(said[a] == found[b] for a, b in (("commit", "source_commit"), ("archive_sha256",) * 2, ("native_manifest_sha256",) * 2)),
         "the adopted release's digests are the registry's", "the adopted release's digests are not the registry's")
    hold(all(doc["toolchain"][k] == tool[k] for k in ("elan", "lean_commit", "release_tarball_sha256")) and doc["mathlib"]["rev"] == build["mathlib_rev"]
         and data.get("LEAN/lean-toolchain", b"").decode().strip() == tool["elan"]
         and any(p.get("rev") == build["mathlib_rev"] for p in json.loads(data.get("LEAN/lake-manifest.json", b"{}")).get("packages", []) if p.get("name") == "mathlib"),
         "Lean and Mathlib are the registered build's, in the pins and in the project", "Lean or Mathlib differ between the pins, the project and the registry")
    engine = {p: b for p, b in blobs(repo, commit, "CascadeMemory/consolidation").items() if p.count("/") == 2 and PurePosixPath(p).suffix in (".py", ".lean", ".json")}
    rows = "\n".join(f"{sha(show(p))}  {p}" for p in sorted(engine, key=lambda p: PurePosixPath(p)))
    hold(made["chalkboard"] == commit and made["packager_sha256"] == sha(show("scripts/releases.py")) and made["discovery_and_comparison_sha256"] == sha(rows.encode())
         and made["laboratory"]["manifest_sha256"] == sha(show(v["lab"]["manifest"])) and made["laboratory"]["version"] == v["lab"]["version"],
         "the packager and the instruments are those of that commit", "the packager or an instrument it names is not that commit's")

    # every file: the archive's, the corpus's, or written by the packager
    raw = show(found["archive"])
    hold(sha(raw) == found["archive_sha256"], "the archive at that commit is the registered one", "the archive at that commit is not the registered one")
    with zipfile.ZipFile(BytesIO(raw)) as z:
        adopted = {n.removeprefix("NATIVE/"): z.read(n) for n in z.namelist() if n.startswith("NATIVE/") and not n.endswith("/")}
    # an adopted edition that held the corpus lends the next one its other files alone: the corpus is that of the commit
    earlier = {n for n in adopted if n.startswith("LEAN/CascadeMemory/") or n in ("LEAN/CorpusAudit.lean", "EDITION.json")} if "EDITION.json" in adopted else set()
    adopted = {n: b for n, b in adopted.items() if n not in earlier}
    kept = adopted.keys() - WRITTEN
    differ = [n for n in kept if data.get(n) != adopted[n]]
    hold(not differ, f"the {len(kept)} files of the adopted release that the packager leaves alone are there unchanged", f"files of the adopted release are missing or changed: {few(differ)}")
    tree = {p: b for p, b in blobs(repo, commit, "CascadeMemory").items() if p.endswith(".lean")}
    corpus = {n.removeprefix("LEAN/"): b for n, b in data.items() if n.startswith("LEAN/CascadeMemory/")}
    foreign = [n for n, b in corpus.items() if tree.get(n) != blob_id(b)]
    hold(not foreign, f"all {len(corpus)} corpus modules are that commit's", f"corpus modules that are not that commit's: {few(foreign)}")
    apart = json.loads(show("CascadeMemory/consolidation/settings.json"))["exclude"]        # directories that commit keeps out of its mathematics
    aside = sorted(n for n in tree if n.split("/")[1] in apart)
    missed = [n for n in tree if n not in corpus and n not in aside]
    hold(not missed, "no module of the corpus is left out", f"modules of the corpus left out: {few(missed)}")
    hold(doc["corpus"]["tree"] == git(repo, "rev-parse", f"{commit}:CascadeMemory").strip() and doc["corpus"]["modules"] == len(corpus),
         "the corpus's tree and count are as pinned", "the corpus's tree or count is not as pinned")
    other = data.keys() - kept - {f"LEAN/{n}" for n in corpus} - WRITTEN
    hold(not other, "no file is of unknown origin", f"files of unknown origin: {few(other)}")
    before, after = (x.decode().splitlines() for x in (adopted["LEAN/lakefile.toml"], data.get("LEAN/lakefile.toml", b"")))
    lost = [x for x in before if x not in after and not x.startswith("defaultTargets")]
    targets = [set(re.findall(r'"([^"]+)"', next((x for x in xs if x.startswith("defaultTargets")), ""))) for xs in (before, after)]
    if earlier:
        targets[0] -= {"CascadeMemory", "CorpusAudit"}
    added = [x for x in after if x not in before and x.strip() and not x.startswith(("#", "defaultTargets"))]
    hold(not lost and targets[0] < targets[1] and set(added) <= {'name = "CascadeMemory"', 'globs = ["CascadeMemory.+"]', 'name = "CorpusAudit"'},
         "the project is the adopted one with the corpus and its audit added", f"the project was changed otherwise: {few([*lost, *added])}")

    # modules: one place each, every import resolved, every corpus module in the audit
    place, twice = {}, []
    for n in data:
        if n.startswith("LEAN/") and n.endswith(".lean"):
            m = n[5:-5].replace("/", ".")
            twice += [m] if place.setdefault(m.casefold(), m) != m else []
    roots = {m.split(".")[0] for m in place.values()}
    hold(not twice and not roots & UPSTREAM and "CascadeMemory" not in {n[5:].split("/")[0].removesuffix(".lean") for n in adopted if n.startswith("LEAN/")},
         "no module has a second place or an upstream name", f"modules with a second place, or under an upstream root: {few([*twice, *(roots & UPSTREAM)]) or 'CascadeMemory in the adopted release'}")
    names = set(place.values())
    mathematics = [n for n in data if n.startswith("LEAN/CascadeMemory/") and n.endswith(".lean")]
    loose = {f"{n[5:-5].replace('/', '.')} imports {d}" for n in mathematics for d in imports(data[n].decode()) if d not in names and d.split(".")[0] not in UPSTREAM}
    hold(not loose, "every import of the corpus resolves inside it or upstream", f"imports that resolve nowhere: {few(loose)}")
    audited = {d for d in imports(data.get("LEAN/CorpusAudit.lean", b"").decode()) if d.startswith("CascadeMemory.")}
    wanted = {n[5:-5].replace("/", ".") for n in mathematics}
    hold(audited == wanted, "its audit imports every corpus module", f"its audit leaves out or adds: {few(audited ^ wanted)}")
    if again:
        with tempfile.TemporaryDirectory() as t:
            git(repo, "clone", "-q", "--shared", "--no-checkout", str(Path(repo).resolve()), f"{t}/src")
            git(f"{t}/src", "checkout", "-q", "--detach", commit)
            p = subprocess.run([sys.executable, "-I", "-B", f"{t}/src/scripts/releases.py", "candidate", doc["version"], f"{t}/out"], capture_output=True, text=True)
            fresh = {q.relative_to(f"{t}/out/NATIVE").as_posix(): sha(q.read_bytes()) for q in Path(f"{t}/out/NATIVE").rglob("*") if q.is_file()} if not p.returncode else {}
            mine = {n: sha(b) for n, b in data.items()}
            hold(bool(fresh) and fresh == mine, "that commit's packager writes the same bytes again",
                 f"made again from that commit it differs: {few([n for n in fresh.keys() | mine.keys() if fresh.get(n) != mine.get(n)]) if fresh else p.stdout[-300:] + p.stderr[-300:]}")
    return {"holds": False if bad else True if again else None, "version": doc["version"], "corpus_commit": commit, "native_manifest_sha256": sha((where / "NATIVE_MANIFEST.sha256").read_bytes()),
            "problems": bad, "established": good,
            **({"written_by_hand": page} if page else {}), "set_apart_by_the_commit": aside, "not_established": LATER + ([] if again else ["that its audit, project and pins are what the packager writes: --read-only did not run it"])}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", type=Path)
    ap.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[1])
    ap.add_argument("--read-only", action="store_true")
    a = ap.parse_args(argv)
    try:
        out = check(a.dir.resolve(), a.repo, not a.read_only)
    except (Unchecked, OSError, KeyError, zipfile.BadZipFile, UnicodeDecodeError) as e:
        print(json.dumps({"holds": None, "could_not_check": f"{type(e).__name__}: {e}"}, indent=1))
        return 2
    print(json.dumps(out, indent=1))
    return {True: 0, False: 1, None: 2}[out["holds"]]


if __name__ == "__main__":
    sys.exit(main())
