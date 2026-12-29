"""lab_status `identity` and a workspace's place on main, over a small mirror: python CascadeServer/tests/identity_test.py"""
import json, os, pathlib, subprocess, sys, tempfile

SERVER = pathlib.Path(__file__).resolve().parents[1]; REPO = SERVER.parent
T = pathlib.Path(tempfile.mkdtemp())
os.environ.update(CASCADE_ROOT=str(T), CASCADE_GW_STATE=str(T / "gw"), CASCADE_REPO_SNAPSHOT=str(REPO)); (T / "gw").mkdir()
sys.path.insert(0, str(SERVER / "gateway"))
from cascade_gateway import core as C, identity as ID, questions as Q  # noqa: E402

bad = 0


def ok(good, what, seen=""):
    global bad
    bad += not good; print(("PASS " if good else "FAIL ") + what + ("" if good else f"\n     {str(seen)[:900]}"))


def git(repo, *a):
    return subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t@t", *a], check=True, capture_output=True, text=True).stdout.strip()


work = T / "work"; (work / "srv").mkdir(parents=True); git(work, "init", "-q", "-b", "main")


def commit(name, text):
    (work / name).write_text(text); git(work, "add", "-A"); git(work, "commit", "-qm", "x"); return git(work, "rev-parse", "HEAD")


(work / "VERSIONS.json").write_text(json.dumps({"software": {"s": {"name": "S", "version": "1.0.0", "paths": ["srv/"], "interface": {"tools": "srv"}}}}))
a = commit("srv/a.py", "a = 1\n"); b = commit("srv/a.py", "a = 2\n")
r = ID.identity(a); ok(r["adopted"]["release"] == C.versions()["cascade"]["active_release"] and "developing" not in r and "software" not in r, "without a mirror it says what it knows", r)
C.MIRROR.parent.mkdir(parents=True); git(T, "clone", "-q", "--mirror", str(work), str(C.MIRROR))
REL = C.versions()["cascade"]["active_release"]; x, y, _ = REL.split(".")
said = {"edition": REL, "revision": b, "classes": {"M0": 3}, "additions": 9, "unresolved": 0, "version": {"status": "proposed", "level": "minor", "because": ["9 additions"]}, "note": "n"}
real_last = Q.last_edition; Q.last_edition = lambda got=...: globals()["said"]
r = ID.identity(a); s = r["software"]["s"]
ok(r["developing"]["main"] == b and s["is"] == "1.0.0" and s["main_is_ahead_by"] == 1, "a deployment behind main says by how much", r)
p = r["prospective"]; ok(p["label"] == f"{x}.{int(y) + 1}.0-dev.{b[:12]}" and p["number"] == f"{x}.{int(y) + 1}.0" and p["over"] == REL and "adopted by nobody" in p["standing"], "the mathematics in development has a name of its own", r)
# its table, over a small served edition
row = lambda n, tier, file, kind="theorem": {"name": n, "tier": tier, "file": file, "line": 3, "kind": kind, "digests": {"statement": "s" + n, "closure": "c" + n}, "refs": {"statement": [], "proof": []}}  # noqa: E731
rows = [row("A.x", "foundation", "Cascade/A.lean"), *(row(f"B.t{i}", "research", "CascadeMemory/Form/Glue/T.lean") for i in range(3)), row("C.d", "research", "CascadeMemory/Language/D.lean", "definition")]
ed = T / "edition"; (ed / "comparison").mkdir(parents=True); (ed / "comparison/edition.json").write_text(json.dumps({"shown": [{"what": "changed (M3)", "count": 1, "names": ["A.x"]}]}))
real = ID.ED.served, ID.F.load
ID.ED.served, ID.F.load = lambda: (ed, {"revision": b, "stages": {"views": {"code": {"views.py": "1"}, "config": {}}}}), lambda: (ID.F.Facts(ed, {}, {q["name"]: q for q in rows}, {}), None)
t = ID.changes(limit=2)
ok(t["added"]["written"] == 4 and t["areas"] == {"Form": 3, "Language": 1} and [q["name"] for q in t["changes"]] == ["B.t0", "B.t1"] and t["next_offset"] == 2, "its table lists every declaration somebody added, a page at a time", t)
ok(t["changed_in_the_adopted_release"][0]["names"] == ["A.x"] and "A.x" not in json.dumps(t["changes"]) and t["changes"][0]["closure"] == "cB.t0", "what changed in the adopted release stands first, and each row has its digests", t)
t = ID.changes("Form.Glue", offset=2); ok(t["added"]["here"] == 3 and [q["name"] for q in t["changes"]] == ["B.t2"] and "next_offset" not in t, "one part of it", t)
doc = json.loads((ed / "comparison/edition.json").read_text()); (ed / "comparison/edition.json").write_text(json.dumps({**doc, "added": ["B.t1"]}))
t = ID.changes(); ok([q["name"] for q in t["changes"]] == ["B.t1"] and t["areas"] == {"Form": 1}, "where the adopted release holds a corpus, only what came after it is added", t)
# 34-V32: the edition is taken away after the heading was read; heading and table are still of the one comparison read
kept, taken = (ed / "comparison/edition.json").read_text(), ID.F.load
def gone():
    (ed / "comparison/edition.json").unlink(); return taken()
ID.F.load = gone; t = ID.changes(); ID.F.load = taken; (ed / "comparison/edition.json").write_text(kept)
ok([q["name"] for q in t["changes"]] == ["B.t1"] and t["changed_in_the_adopted_release"][0]["names"] == ["A.x"], "a comparison is read once: taken away meanwhile, the table is still its own", t)
# 34-V28: the edition came to name a later commit of the same corpus; the comparison was made at the earlier one
fake, Q.last_edition = Q.last_edition, real_last
ID.ED.served = lambda: (ed, {"revision": "f" * 40, "stages": {}})
(ed / "comparison/edition.json").write_text(json.dumps({**json.loads(kept), "edition": REL, "revision": b, "version": {"status": "unchanged", "level": "none"}}))
p = ID.changes()["prospective"]
ok(p["revision"] == "f" * 40 and p["label"].endswith("f" * 12) and p["compared_at"] == b, "the mathematics in development is named by the revision the edition names, and says where it was compared", p)
ID.ED.served = lambda: (ed, {"revision": b, "stages": {}}); p = ID.prospective()
ok(p["revision"] == b and "compared_at" not in p, "and by the one revision when they are the same", p)
Q.last_edition = fake; (ed / "comparison/edition.json").write_text(kept); ID.ED.served = lambda: (ed, {"revision": b, "stages": {"views": {"code": {"views.py": "1"}, "config": {}}}})
g = ID.ED.stamp()["generator"]; ID.ED.served = lambda: (ed, {"revision": b, "stages": {"views": {"code": {"views.py": "2"}, "config": {}}}})
ok(len(g) == 16 and ID.ED.stamp()["generator"] != g, "a view says which generator made it, and another generator says so", g)
ID.ED.served, ID.F.load = real
said = {**said, "unresolved": 1, "version": {"status": "lower_bound", "level": "minor", "no_number_because": ["1 declarations are unresolved"]}}
p = ID.prospective(); ok("number" not in p and p["at_least"] == f"{x}.{int(y) + 1}.0" and p["label"] == f"{REL}+dev.{b[:12]}" and p["no_number_because"], "while something is unresolved there is a lower bound and no number", p)
said = {**said, "unresolved": 0, "version": {"status": "unchanged", "level": "none", "because": [], "no_number_because": ["as adopted"]}}
p = ID.prospective(); ok("number" not in p and (p["at_least"], p["label"]) == (REL, f"{REL}+dev.{b[:12]}"), "while nothing has changed no later number is given", p)
said = {**said, "edition": "0.0.9"}; ok(ID.prospective() is None, "a comparison with an earlier release gives the new one no number", ID.prospective())
said = None; p = ID.identity(a)["prospective"]; ok(p == {"absent": ID.NOT_COMPARED}, "an edition that was not compared says so", p)
c = commit("notes.txt", "n"); git(C.MIRROR, "fetch", "-q"); s = ID.identity(b)["software"]["s"]
ok(s["is"] == f"1.0.0+1.g{b[:12]}" and s["main_is_ahead_by"] == 0, "changes elsewhere do not make it stale", s)
ok("software" not in ID.identity("f" * 40), "a commit the mirror lacks has no version", ID.identity("f" * 40))
gd = C.ws_gitdir("w"); gd.parent.mkdir(parents=True); (C.WS_ROOT / "w/repo").mkdir(parents=True); git(T, "clone", "-q", "--bare", str(work), str(gd))
git(gd, "update-ref", "refs/remotes/origin/main", a); C.ws_meta_path("w").parent.mkdir(exist_ok=True); C.atomic_json(C.ws_meta_path("w"), {"ws": "w", "kind": "research", "foundation": C.ordinary_build_name()})
ok(ID.pin("w") == {"stands_on": a, "main_is_ahead_by": 2, "to_bring_it_up": ID.pin("w")["to_bring_it_up"]}, "a workspace behind main says so", ID.pin("w"))
C.atomic_json(C.ws_meta_path("w"), {"ws": "w", "kind": "research", "foundation": "0.9+lean4.1.0"})
ok("fresh workspace" in ID.pin("w")["to_bring_it_up"], "one on another build is told that no synchronization crosses builds", ID.pin("w"))
C.atomic_json(C.ws_meta_path("w"), {"ws": "w", "kind": "research", "foundation": C.ordinary_build_name()})
git(gd, "update-ref", "refs/remotes/origin/main", c); ok(ID.pin("w") == {"stands_on": c, "main_is_ahead_by": 0}, "one on it has nothing to bring up", ID.pin("w"))
sys.exit(bool(bad))
