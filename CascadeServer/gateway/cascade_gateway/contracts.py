"""Disposable views of config/surface.json. Never grant access or execute a suggested call here."""
from collections import Counter
import re

# RecordedMCP accepts commission and participant_id even for operations without those parameters.
# Only these operations skip the implicit, stateful first delivery in app._with_leads.
NO_LEADS = frozenset(("guide", "work_update", "compared", "opening_leads", "participant_issue", "question_answer", "first_reading"))
USAGE = "The gateway records usage."
LEADS = "MCP may attach and record an issued specialist's first opening leads."
COSTS = ("cheap", "workspace", "heavy")
FILLER = frozenset("a an and are at by can do does for from how i in is it my of on or the this to we what where which with".split())


def words(text):
    return set(re.findall(r"[^\W_]+", text.casefold())) - FILLER


def score(need, phrase):
    """Prefer stronger overlap and full coverage. A lone shared word of a long phrase is insufficient."""
    terms = words(phrase)
    overlap = len(terms & need)
    return (overlap, overlap / len(terms)) if overlap and overlap * 2 >= len(terms) else (0, 0)


def supported(entry, available):
    """Missing optional context suppresses a recommendation, never a direct operation."""
    return (isinstance(entry, dict) and entry.get("cost") in COSTS and isinstance(entry.get("verify"), str)
            and entry["verify"] in available and isinstance(entry.get("writes"), str)
            and entry["writes"].strip().lower() not in ("", "unknown")
            and isinstance(entry.get("occasion"), list) and bool(entry["occasion"])
            and all(isinstance(p, str) and words(p) for p in entry["occasion"]))


def rank(need, entries, *, available=None):
    """Rank only the entries already admitted for this caller. Verify targets must also be available."""
    available = entries if available is None else available
    query = words(need)
    scored = []
    for name, entry in entries.items():
        if not supported(entry, available):
            continue
        hits, coverage = max(score(query, phrase) for phrase in entry["occasion"])
        if hits:
            scored.append((-hits, -coverage, COSTS.index(entry["cost"]), name))
    return [name for *_, name in sorted(scored)]


def cost(name, entry, arguments=None):
    """Estimate the ordinary call, adjusted for known expensive variants. No estimate of waiting time."""
    if entry.get("cost") not in COSTS:
        return "unknown"
    args = arguments or {}
    if (name == "existing" and args.get("files")
            or name == "search_theorems" and args.get("match") == "loogle"
            or name == "find_related_mathlib_results" and args.get("pattern") is not None):
        return "workspace"
    if name == "lean_check" and args.get("connected"):
        return "heavy"
    return entry["cost"]


def path_cost(names, entries, *, arguments=None):
    """Count the entire proposed path, including each repeated call, verification and poll supplied.
    Do not follow verify recursively or infer how many retries, people or inspections a task needs.
    """
    names = list(names)
    if arguments is None:
        arguments = [None] * len(names)
    counts = Counter(cost(n, entries.get(n, {}), a) for n, a in zip(names, arguments, strict=True))
    return {"calls": len(names), "by_cost": dict(counts),
            "cost": next((k for k in ("unknown", *reversed(COSTS)) if counts[k]), "unknown")}


def effects(name, entry, *, mcp=True, arguments=None):
    """Possible effects, even for a lookup. Omit a conditional write only when the branch excludes it."""
    out = [USAGE]
    if mcp and name not in NO_LEADS:
        out.append(LEADS)
    writes = entry.get("writes") or "unknown"
    if arguments is not None and writes != "unknown":
        a = arguments
        if (name == "existing" and not a.get("files")
                or name == "opening_leads" and a.get("kind")
                or name == "bank_applications" and a.get("count_only") is True
                or name == "bank_add" and a.get("case") is None
                or name == "search_theorems" and a.get("match") != "loogle"
                or name == "find_related_mathlib_results" and a.get("pattern") is None
                or name == "lesson_invite" and a.get("action", "list") == "list"):
            writes = "nothing"
    if writes != "nothing":
        out.append(writes)
    return out


def consumers(surface):
    """Reverse declared verification, read-back and alias links. No inference about runtime callers."""
    tools = surface["tools"]
    result = {name: [] for name in tools}
    for name, entry in tools.items():
        if (target := entry.get("verify")) in tools:
            result[target].append(("verify", name))
        for reader in set(re.findall(r"\b[a-z][a-z0-9_]*\b", entry["read_back"])) & tools.keys():
            result[name].append(("read_back", reader))
    for kind, rows in [("rest", surface["rest"]), *surface["services"].items()]:
        for route, entry in rows.items():
            if (target := entry.get("as")) in tools:
                result[target].append((kind, route))
    return {k: sorted(v) for k, v in result.items()}
