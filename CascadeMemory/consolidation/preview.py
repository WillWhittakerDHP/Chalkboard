#!/usr/bin/env python3
"""The whole population read for consolidation, and nothing changed: what could become one, what must not, and what each would touch.

    preview.py [--out FILE]                      the summary; --out writes every family and every verified reuse with it
    preview.py --class C | --between B [--offset N] [--limit N]        the families themselves
    preview.py --against FILE                    does an earlier preview still stand, and what moved

Between: `old-old` (all in the adopted release), `old-new`, `new-new`.  A family `waits on the foundation` when the declaration to
keep, or one that a merge would edit, belongs to the adopted release (issue 2 lists what is planned for them).

Five things are counted apart and never added up:

    candidates        families the finder proposes, by class.  Equal content is structure; an equivalence is a theorem somebody proved
    verified reuse    parts of proofs that Lean's kernel accepted replaced by a theorem that is already there, or by one shared lemma
    residuals         candidates nothing has been decided about
    distinctions      classes that say their members are not the same (a converse, one direction, a special case, other labels)
    not covered       what was left out, not compiled, or tried without a result

`size` is the size of proof terms in nodes: `saved` is what the kernel-checked replacement removed from those proofs.  It is not a
number of declarations, and a shorter proof is not a merged one: `declarations` counts separately what merging a family would delete."""
import argparse
import collections
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import tree  # noqa: E402
import dependencies as D  # noqa: E402
import families as FA  # noqa: E402

SCHEMA = "CASCADE-CONSOLIDATION-PREVIEW-1"


def read(home):
    fams = {}
    for p in sorted((home / "index").glob("families.*.json")):
        fams.update(tree.read_json(p))
    with (home / "facts" / "facts.jsonl").open(encoding="utf-8") as fh:
        facts = {r["name"]: r for r in map(json.loads, fh)}
    leads = tree.read_json(home / "reasoning" / "leads.json")
    return tree.read_json(home / "EDITION.json"), fams, facts, leads


def between(f):
    tiers = {m["tier"] for m in f["members"]}
    return "old-old" if tiers == {"foundation"} else "new-new" if "foundation" not in tiers else "old-new"


def family(f, facts):
    names = sorted({m["name"] for m in f["members"]})
    users = {u for m in f["members"] for us in (m.get("callers") or {}).values() for u in us} - set(names)
    size = [sum((facts.get(n) or {}).get("size") or [0, 0]) for n in names]
    keep = (f.get("survivor") or {}).get("name") if isinstance(f.get("survivor"), dict) else f.get("survivor")
    same = f["class"] in FA.SAME
    where = between(f)
    return {"id": f["id"], "class": f["class"], "between": where, "says_they_are_the_same": same, "members": names, "keep": keep,
            "standing": f["standing"]["status"], "waits_on_the_foundation": f["standing"]["status"] == "foundation" or
            (where != "new-new" and (facts.get(keep) or {}).get("tier") != "foundation"),
            "affected_callers": len(users), "affected_files": len(f.get("touch_files") or ()),
            "declarations_a_merge_would_delete": len(names) - 1 if same else 0, "nodes_in_members": sum(size)}


def reuse(leads):
    out = []
    for x in leads.get("leads") or []:
        t = x.get("trial") or {}
        if x["kind"] not in ("proved_inside", "common_part"):
            continue
        row = {"id": x["id"], "kind": x["kind"], "names": x["names"], "result": t.get("result", "not tried"), "saved": None}
        if t.get("result") == "kernel":
            pairs = [t["size"]] if x["kind"] == "proved_inside" else [u["size"] for u in t.get("uses") or [] if u.get("size")]
            if pairs and all(isinstance(p, list) and len(p) == 2 for p in pairs):
                row["saved"] = sum(a - b for a, b in pairs) - (t.get("lemma_size") or 0 if x["kind"] == "common_part" else 0)
            row["adds_declarations"] = int(x["kind"] == "common_part")
        out.append(row)
    return out


def preview(home):
    doc, fams, facts, leads = read(home)
    rows = sorted((family(f, facts) for f in fams.values()), key=lambda r: r["id"])
    used = reuse(leads)
    table = collections.Counter((r["class"], r["between"]) for r in rows)
    same = [r for r in rows if r["says_they_are_the_same"]]
    free = [r for r in same if not r["waits_on_the_foundation"]]
    good = [r for r in used if r["result"] == "kernel"]
    cov = doc.get("coverage") or {}
    found, kept = (leads.get("meta") or {}).get("found") or {}, (leads.get("meta") or {}).get("kept") or {}
    body = {"schema": SCHEMA, "of": {"revision": doc.get("revision"), "foundation": doc.get("foundation_build"), "outputs": doc.get("outputs"),
                                     "tool": tree.file_sha(__file__)[:16]},
            "coverage": {"files": cov.get("files"), "not_compiled": cov.get("not_compiled"), "left_out": cov.get("left_out"), "declarations": len(facts),
                         "by_tier": dict(sorted(collections.Counter(r["tier"] for r in facts.values()).items())),
                         "proof_leads_found_but_not_kept": {k: found[k] - kept.get(k, 0) for k in sorted(found) if found[k] > kept.get(k, 0)}},
            "candidates": {"families": len(rows), "by_class_and_between": {c: {b: table[(c, b)] for b in ("old-old", "old-new", "new-new") if table[(c, b)]}
                                                                           for c in sorted({r["class"] for r in rows})}},
            "verified_reuse": {"by_result": dict(sorted(collections.Counter(f"{r['kind']}: {r['result']}" for r in used).items())),
                               "shorter": sum(1 for r in good if (r["saved"] or 0) > 0), "not_shorter": sum(1 for r in good if r["saved"] is not None and r["saved"] <= 0),
                               "size_not_known": sum(1 for r in good if r["saved"] is None),
                               "largest": sorted((r for r in good if r["saved"]), key=lambda r: (-r["saved"], r["id"]))[:5],
                               "note": "each was accepted by itself; they overlap, so their savings do not add up"},
            "residuals": {"same": len(same), "free_to_merge": len(free), "wait_on_the_foundation": len(same) - len(free),
                          "affected_callers_of_the_free": sum(r["affected_callers"] for r in free),
                          "declarations_the_free_would_delete": sum(r["declarations_a_merge_would_delete"] for r in free)},
            "distinctions": dict(sorted(collections.Counter(r["class"] for r in rows if not r["says_they_are_the_same"]).items())),
            "changed": "nothing"}
    body["digest"] = tree.digest_obj([body, rows, used])[:32]
    return body, rows, used


def against(old, body, rows):
    was = {r["id"]: r for r in old.get("families") or []}
    now = {r["id"]: r for r in rows}
    moved = sorted(k for k in was.keys() & now.keys() if was[k] != now[k])
    same_in = old.get("of") == body["of"]
    return {"stands": old.get("digest") == body["digest"], "inputs_are_the_same": same_in,
            "inputs_that_differ": sorted(k for k in body["of"] if (old.get("of") or {}).get(k) != body["of"][k]),
            **({"defect": "the same inputs gave another result"} if same_in and old.get("digest") != body["digest"] else {}),
            "families": {"gone": sorted(was.keys() - now.keys()), "new": sorted(now.keys() - was.keys()), "moved": moved}}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--from", dest="where", type=pathlib.Path, default=D.EDITION)
    ap.add_argument("--out")
    ap.add_argument("--class", dest="cls")
    ap.add_argument("--between", choices=("old-old", "old-new", "new-new"))
    ap.add_argument("--against")
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--limit", type=int, default=20)
    a = ap.parse_args(argv)
    if not (a.where / "EDITION.json").is_file():
        raise D.Refused("no edition here to read")
    body, rows, used = preview(a.where.resolve())
    if a.out:
        pathlib.Path(a.out).parent.mkdir(parents=True, exist_ok=True)
        tree.write_json(pathlib.Path(a.out), {**body, "families": rows, "reuse": used})
    if a.against:
        old = tree.read_json(pathlib.Path(a.against))
        if old.get("schema") != SCHEMA:
            raise D.Refused(f"{a.against} is not a preview")
        res = {"of": body["of"], "digest": body["digest"], **against(old, body, rows)}
    elif a.cls or a.between:
        pick = [r for r in rows if (not a.cls or r["class"] == a.cls) and (not a.between or r["between"] == a.between)]
        hi = a.offset + a.limit
        res = {"of": body["of"], "count": len(pick), "next_offset": hi if hi < len(pick) else None, "families": pick[a.offset:hi]}
    else:
        res = body
    print(json.dumps(res, indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
