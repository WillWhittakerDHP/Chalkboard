"""Return evidence about the particular reading. No store, inference of permission or certificate of proof."""
from __future__ import annotations

from collections import Counter
import hashlib
import json

from . import core as C, edition as ED, stated


def sha(path):
    try:
        return hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError:
        return None


def job(ws, workspace, profile, args, of):
    """Only named inputs are observed. A mounted corpus need not have been read by a job."""
    if profile not in ("python", "lab", "sync"):
        return None
    d, doc = of
    resident = profile == "sync"
    script = {"lab": "CascadeLab/bin/cascadelab", "sync": "CascadeMemory/consolidation/sync.py"}.get(
        profile, args[0] if args else "")
    files = [script] if not resident else []
    files += [a for a in args if isinstance(a, str) and a.endswith((".py", ".lean", ".toml", ".json", ".jsonl", ".csv"))]
    before = {n: C.file_mark(ws, n) for n in set(files)}
    origin = sha(d / "reader" / script) if resident and d else before.get(script, (None,))[0]
    losses = ["dynamic imports and incidental reads are unknown"]
    if any(not h for h, _ in before.values()) or not origin:
        losses.append("some file digests unavailable")
    rev = C.git(ws, "rev-parse", "HEAD", check=False).strip() if C.ws_gitdir(ws).exists() else None
    return before, {"origin": "resident" if resident else "workspace", "script": script, "executable": origin,
                    "revision": rev, "foundation": workspace.get("build_id"), "rule": profile,
                    "inputs": ED.digest([args, sorted((n, h) for n, (h, _) in before.items())]),
                    "coverage": "entry script, arguments and named source files", "losses": losses,
                    "mounted": {"edition": d.name, "revision": doc.get("revision"), "outputs": doc.get("outputs")} if d else None}


def finished(source, ws, exit_code):
    before, receipt = source
    moved = any(C.file_mark(ws, n) != v for n, v in before.items())
    if moved:
        receipt["losses"].append("a named input changed during execution")
    return {**receipt, "exit": exit_code, "partial": bool(exit_code or moved), "mixed": moved}


def output(rec, out, err, limit, errors):
    """A tail is not a whole answer. Preserve the decision on replay of a check_id."""
    if not (receipt := rec.pop("receipt", None)):
        return {}
    lost = len(out) > limit or len(err) > errors
    losses = receipt["losses"] + (["job output truncated"] if lost else [])
    return {"receipt": {**receipt, "partial": lost or receipt["partial"], "losses": losses}}


def _parameters(row):
    """Use the facts' Lean flags. Do not invent premises from a complex pretty-printed expression."""
    flags = row.get("binders")
    if flags is None:
        return None
    shown, tail = stated.binders(row)
    rest = tail.split(" → ")
    if not tail or len(flags) != len(shown) + len(rest) - 1 or any(
            c in tail for c in "∀∃([{⦃⟨"):
        return None
    return [t for (_, _, t) in shown] + rest[:-1]


def declaration(row, users, complete):
    item = {"name": row["name"], "unit": row["module"], "statement": row["digests"]["statement"],
            "binders": _parameters(row)}
    names = sorted({n for group in users.values() for n in group})
    if complete and len(names) <= 32:
        item["users"] = names
    return item


def _selection(res, projection, query, limit, losses):
    """Keep digests of the question and the ordered answer, never the question text."""
    item = {"query_sha256": ED.digest(query), "limit": limit}
    if res.get("run"):
        item.update(run=res["run"], offset=res.get("offset", 0))
        if res.get("not_looked_for"):
            losses.append("some candidate kinds unavailable")
    if projection == "loogle":
        item["outcome"] = res.get("outcome")
        if item["outcome"] not in ("matches", "no_match"):
            losses.append("Loogle did not complete the search")
            return item
    if projection == "related":
        counts = res.get("counts") or {}
        groups = {k: res[k] for k in counts if isinstance(res.get(k), list)}
        if not groups or groups.keys() != counts.keys() or any(
                type(n) is not int or n < len(groups[k]) for k, n in counts.items()):
            losses.append("result counts unknown")
            return item
        item.update(selection=ED.digest(groups), selected=sum(map(len, groups.values())), total=sum(counts.values()))
    elif isinstance(res.get("results"), list):
        rows = res["results"]
        item.update(selection=ED.digest(rows), selected=len(rows))
        # Pattern counts only the rows shown. Name search returns no count or extra row.
        if projection == "pattern":
            total = len(rows) if res.get("truncated") is False else None
        elif projection == "name":
            total = len(rows) if len(rows) < limit else None
        else:
            total = res.get("total", res.get("count", res.get("matched")))
        if type(total) is int and total >= len(rows):
            item["total"] = total
    else:
        losses.append("result selection unknown")
        return item
    if "total" not in item:
        losses.append("result total unknown")
    elif item["selected"] < item["total"] and "result limited" not in losses:
        losses.append("result limited")
    return item


def read(res, rule, *, stamp=None, stage=None, population=None, unit=None, projection=None, losses=(), script=None,
         query=None, limit=None):
    if not isinstance(res, dict) or res.get("state") in ("queued", "running"):
        return res
    stamp = stamp or {}
    doc = {}
    if stamp.get("edition"):
        of = ED.served()
        if not of[0] or of[0].name != stamp["edition"] or stamp.get("outputs") != of[1].get("outputs"):
            raise C.GatewayError("the rows and the receipt belong to different editions")
        doc = of[1]
        stamp = ED.stamp(of=of)
    index = ED.output(doc, stage) if stage else None
    pop = population or {}
    cov = (doc or {}).get("coverage") or {}
    excluded = (pop.get("coverage") or {}).get("left_out_count", cov.get("left_out"))
    losses = list(losses)
    if res.get("truncated") or res.get("next_offset") is not None:
        losses.append("result limited")
    if res.get("complete") is False:
        losses.append("incomplete coverage")
    if (pop.get("coverage") or {}).get("ambiguous_names_omitted"):
        losses.append("ambiguous names omitted")
    if res.get("state") in ("failed", "unavailable", "stale"):
        losses.append("reading unavailable")
    if stage and not index:
        losses.append("stage output not verified")
    selection = {}
    if limit is not None:
        if projection == "loogle":
            # The completed poll carries its own index, independent of the served edition.
            meta = res.get("index") or {}
            index = meta.get("key")
            pop = {**pop, "revision": meta.get("source_revision")}
            if isinstance(meta.get("left_out"), list):
                excluded = len(meta["left_out"])
            if not index or not pop["revision"]:
                losses.append("Loogle index identity unknown")
            if meta.get("current") is not True:
                losses.append("Loogle index not confirmed current")
        if excluded is None:
            losses.append("population coverage unknown")
        selection = _selection(res, projection, query, limit, losses)
    item = {"origin": "resident", "rule": rule, "projection": projection, "unit": unit,
            "foundation": pop.get("foundation") or stamp.get("foundation_build") or res.get("build_id") or res.get("build"),
            "revision": pop.get("revision") or stamp.get("revision"), "edition": stamp.get("edition"),
            "index": index or (pop.get("structure") or {}).get("sha256") or res.get("index_key"),
            "population": pop.get("name") or stage, "exclusions": excluded,
            "coverage": "partial" if losses or excluded else "unknown" if excluded is None else "published population",
            "losses": losses, "partial": bool(losses or excluded)}
    if res.get("answered_from"):
        item["answered_from"] = res["answered_from"]
    if stamp.get("built_revision"):
        item.update(built_revision=stamp["built_revision"], revision=stamp.get("revision"))
    if stamp.get("sources"):
        item["sources"] = stamp["sources"]
    if stamp.get("retained"):
        item["retained"] = True
    if script:
        item.update(script=script, executable=sha(C.REPO_SNAPSHOT / script), inputs=index)
    if not selection and isinstance(res.get("results"), list):
        item["selected"] = len(res["results"])
    if not selection and isinstance(res.get("total"), int):
        item["total"] = res["total"]
    item.update(selection)
    return {**res, "receipt": {k: v for k, v in item.items() if v is not None}}


def compared(a, b, mapping=None):
    """Compare what the caller supplied. No effect or lookups, and nothing here authenticates an input."""
    if not all(isinstance(r, dict) and len(json.dumps(r)) <= 32768 for r in (a, b)) or (
            mapping is not None and (not isinstance(mapping, dict) or len(mapping) > 1)):
        raise C.GatewayError("give two receipt objects of at most 32768 characters and at most one name mapping")
    same, differ, missing = [], [], []
    for key in sorted(a.keys() | b.keys()):
        if key not in a or key not in b or a[key] is None or b[key] is None:
            missing.append(key)
        elif a[key] == b[key]:
            same.append(key)
        else:
            differ.append({"field": key, "a": a[key], "b": b[key]})
    if any(r.get("rule") in ("search_theorems", "sweep_candidates") for r in (a, b)):
        missing.extend(k for k in ("query_sha256", "limit", "selection", "total") if k not in a and k not in b)
    out = {"comparable": all(k in same for k in ("rule", "foundation", "index", "projection", "population"))
           and not missing and not differ and a.get("partial") is False and not a.get("losses"),
           "same": same, "differ": differ, "unknown": missing,
           "note": "Client-supplied evidence only. Agreement authenticates neither input and establishes no approval or equivalence."}
    x, y = a.get("declaration"), b.get("declaration")
    if isinstance(x, dict) and isinstance(y, dict) and all(isinstance(r.get("name"), str) for r in (x, y)):
        old, new = x["name"], y["name"]
        known = all(isinstance(r.get("binders"), list) and all(isinstance(t, str) for t in r["binders"])
                    and isinstance(r.get("statement"), str) for r in (x, y))
        if old != new and (mapping or {}).get(old) != new:
            out["change"] = "missing map"
        elif not known:
            out["change"] = "unknown"
        else:
            added, removed = Counter(y["binders"]) - Counter(x["binders"]), Counter(x["binders"]) - Counter(y["binders"])
            out["change"] = ("changed" if added or removed or x["statement"] != y["statement"] or x["binders"] != y["binders"]
                             else "relocation" if old != new or x.get("unit") != y.get("unit") else "same statement")
            out.update(added=list(added.elements()), removed=list(removed.elements()))
        if old != new and all(isinstance(r.get("users"), list) and all(isinstance(n, str) for n in r["users"]) for r in (x, y)):
            out["survivors"] = [{"keep": u["name"], "users_to_check": v["users"]} for u, v in ((x, y), (y, x))]
            out["note"] += " A reference calls for checking a client. It establishes neither necessity nor successful replacement."
    return out
