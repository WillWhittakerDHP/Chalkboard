"""What is in use, in one answer (lab_status `identity`): the adopted mathematics, the mathematics as it develops, the corpus that
is served, and the software that serves it.

Nothing is recorded here. The adopted release comes from VERSIONS.json, the served corpus from its edition, the software from the
commit the gateway runs, and versions from Git by scripts/releases.py of the deployed commit, read from the server's mirror.
"""
from __future__ import annotations

import collections, functools, importlib.util

from . import core as C, edition as ED, facts as F, questions as Q


def mirror(*a):
    """Git over the server's mirror of this repository; None where it cannot answer."""
    if not C.MIRROR.is_dir():
        return None
    return C.git("mirror", "-c", f"safe.directory={C.MIRROR}", *a, bare_dir=C.MIRROR, check=False).strip() or None


def behind(old, new="refs/heads/main", *paths):
    """How many commits `new` has that `old` lacks (touching `paths`), or None if either is not in the mirror."""
    n = old and mirror("rev-list", "--count", f"{old}..{new}", *(("--", *paths) if paths else ()))
    return int(n) if n else None


@functools.lru_cache(1)
def releases():
    """scripts/releases.py of the deployed commit."""
    spec = importlib.util.spec_from_file_location("cascade_releases", C.REPO_SNAPSHOT / "scripts/releases.py")
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


@functools.lru_cache(4)
def software(commit):
    """{component: its version at the deployed commit}, as scripts/releases.py computes it."""
    m = releases(); git, out = m.Git(C.MIRROR), {}
    for key, row in m.software(git, commit).items():
        paths = m.registry(git, commit)[1][key]["paths"]
        out[key] = ({k: row[k] for k in ("name", "is", "version", "released_at", "commit")}, paths)
    return out


def identity(deployed):
    v = C.versions()["cascade"]
    rel = v["releases"][v["active_release"]]
    corpus, main = ED.stamp(), mirror("log", "-1", "--format=%H %cI", "refs/heads/main")
    out = {"adopted": {"release": v["active_release"], "tag": rel["tag"], "build": rel["ordinary_build"],
                       "commit": C.versions()["foundations"][rel["source"]].get("source_commit")},
           "served_corpus": {k: corpus.get(k) for k in ("revision", "current", "foundation_build", "why") if corpus.get(k) is not None}}
    if main:
        head, at = main.split()
        out["developing"] = {"main": head, "committed_at": at, "of": "the server's copy, fetched at each refresh and deploy"}
    out["prospective"] = prospective() or {"absent": NOT_COMPARED}
    try:
        rows = software(deployed) if deployed and mirror("cat-file", "-t", deployed) == "commit" else {}
    except Exception as e:  # noqa: BLE001  the rest of the answer stands
        rows, out["software"] = {}, {"error": f"{type(e).__name__}: {e}"[:300]}
    for key, (row, paths) in rows.items():
        out.setdefault("software", {})[key] = {**row, "main_is_ahead_by": behind(deployed, "refs/heads/main", *paths)}
    return out


NOT_COMPARED = "the served edition was not compared with the adopted release, so the mathematics in development has no number"


def prospective(against=...):
    """The edition that today's served mathematics would make, compared with the last adopted one; None when no comparison was
    made, or only with an earlier release than the one adopted now (until the refresh has read the corpus again). It has a number only when every declaration of the adopted release is classified. Otherwise its label keeps the adopted
    number and `at_least` is the lower bound. Nothing here adopts it. `against`: the comparison, when the caller has read it."""
    since = Q.last_edition(against)
    if not since or since["edition"] != C.versions()["cascade"]["active_release"]:
        return None
    version, rev, over = since.get("version") or {}, str(since.get("revision") or ""), since["edition"]
    least = releases().raised(over, version["level"]) if version.get("level") else None
    whole = version.get("status") == "proposed"
    return {"label": f"{least}-dev.{rev[:12]}" if whole else f"{over}+dev.{rev[:12]}", "over": over,
            **({"number": least} if whole else {"at_least": least, "no_number_because": version.get("no_number_because")}),
            "revision": rev, **({"compared_at": since["compared_at"]} if since.get("compared_at") else {}), "classes": since.get("classes"), "additions": since.get("additions"), "unresolved": since.get("unresolved"),
            "because": version.get("because"), "standing": "developing: not an edition, and adopted by nobody",
            "table": "get_active_foundation(changes=\"all\", or the name of a development)"}


def changes(area="all", offset=0, limit=50):
    """The prospective edition's table against the adopted release: what was changed there, then every declaration somebody wrote
    that it adds, by name with its digests: the whole corpus, or what came after the corpus that release holds.
    `area`: a development, or part of one."""
    against = Q.comparison()                    # read once: the heading and the table are of one comparison
    head, (f, why) = prospective(against), F.load()
    if not head or f is None:
        return {"absent": why or NOT_COMPARED, "changes": []}
    new = set(against["added"]) if "added" in against else None
    added = [r for n, r in sorted(f.rows.items()) if (r["tier"] != "foundation" if new is None else n in new)]
    place = lambda r: r["file"].split("/")[1:-1] or [r["file"].split("/")[-1].removesuffix(".lean")]  # noqa: E731
    want = [] if area == "all" else area.strip("/").replace(".", "/").split("/")
    rows = [r for r in added if place(r)[:len(want)] == want]
    offset, limit = max(0, int(offset)), max(1, min(int(limit), 200))
    return {"prospective": head, "changed_in_the_adopted_release": against.get("shown") or [], "area": area,
            "added": {"written": len(added), "here": len(rows), "kinds": dict(collections.Counter(r["kind"] for r in rows).most_common()),
                      "note": "`additions` of the comparison also counts what Lean generates for these"},
            **({"areas": dict(sorted(collections.Counter(place(r)[0] for r in added).items()))} if area == "all" else {}),
            "offset": offset, **({"next_offset": offset + limit} if offset + limit < len(rows) else {}),
            "changes": [{"name": r["name"], "class": "added", "kind": r["kind"], "home": f"{r['file']}:{r['line']}",
                         "statement": r["digests"]["statement"], "closure": r["digests"]["closure"]} for r in rows[offset:offset + limit]],
            "from": ED.stamp()}


def pin(ws):
    """The main a workspace stands on, and how far main has gone since."""
    at = C.git(ws, "rev-parse", "-q", "--verify", "refs/remotes/origin/main", check=False).strip() or None
    n = behind(at) if at else None
    old = C.build_currency(C.get_ws(ws))
    return None if n is None else {"stands_on": at, "main_is_ahead_by": n,
                                   **({"to_bring_it_up": "publish it, and open a fresh workspace on the present build for the same branch: "
                                       "workspace_sync does not cross builds"} if old else
                                      {"to_bring_it_up": "workspace_sync shows a plan before it changes anything"} if n else {})}
