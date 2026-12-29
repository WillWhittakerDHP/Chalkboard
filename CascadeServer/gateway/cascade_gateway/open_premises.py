"""The premises that applications to cases still leave open, shown wherever the corpus's open statements are.

An open statement of the mathematics is a `Cascade.Wanted`: results assume it by name, and a proof or a refutation in Lean
settles it. An open premise is the same thing for a situation: a hypothesis of a declaration that was applied to a case,
which nothing in the record yet shows to hold of that case, whether the application lists it or says nothing of it. What is concluded there is conditional on it by name, and
evidence about the case settles it, never a proof. So it stays in the case bank and is no `Wanted`.

What is shown is the declaration and the hypothesis as Lean writes it, and nothing of a case: not which, how many families,
or what was observed. The bank gives everybody the same answer, and drawing a family does not change it, so that a blind
reader learns nothing of a draw by comparing two. It is computed when it is asked for.
"""
from __future__ import annotations

import asyncio
import json
import time

from . import core as C, edition as ED, executions as EX, facts as F, stated as ST

KEPT = 30                        # seconds an answer of the bank serves for
LISTED = 40                      # premises listed in one view; the rest are counted
WHERE = "bank_applications(declaration=…) shows the applications you may read"
_LAST: dict = {}


def unsupported(p):
    """Whether a premise of an application stands open: nothing is named for it, or a run is, and that run did not pass or no
    longer stands. Whether evidence that is named shows the premise is a reader's judgment, and not asked here."""
    run = p.get("execution")
    return p.get("status") == "outstanding" or bool(run) and (run.get("verdict") != "pass" or run.get("state") in ("stale", "unreadable"))


def _named(rows, f):
    """(declaration, hypothesis) -> how many applications leave it open, and whether something is concluded there."""
    out = {}

    def add(name, premise, concludes):
        n, concluded = out.get((name, premise), (0, False))
        out[name, premise] = n + 1, concluded or concludes
    for r in rows:
        if "said" in r:
            for name in r["declarations"]:
                for p in (f.get(name) and ST.not_mentioned(f.get(name), r["said"])) or ():
                    add(name, p, r["concludes"])
            continue
        if r.get("run") and not unsupported({"execution": EX.resolve(r["run"]) or {"state": "unreadable"}}):
            continue
        for name in r["declarations"]:
            if f.get(name) and ST.hypothesis(r["premise"], f, ST.statements([name], f)):
                add(name, " ".join(r["premise"].split()), r["concludes"])
                break
    return [{"declaration": n, "premise": p, "applications": k, "conclusion_conditional_on_it": c} for (n, p), (k, c) in sorted(out.items())]


async def current():
    """The open premises now, or None when the bank or the corpus could not be asked."""
    f, _ = F.load()
    if _LAST.get("of", f) is f and _LAST.get("at", 0) + KEPT > time.monotonic():     # kept for the edition they were named on
        return _LAST["rows"]
    rows = None
    if f is not None:
        try:
            code, res = await C.bank_request("POST", "/open-premises", {}, timeout=10)
            rows = await asyncio.to_thread(_named, res["open"], f) if code == 200 else None
        except (OSError, ValueError, KeyError, IndexError, asyncio.TimeoutError, C.GatewayError):
            rows = None
    _LAST.update(at=time.monotonic(), rows=rows, of=f)
    return rows


def areas():
    """module -> its development, as the served views draw them."""
    d, _ = ED.served()
    try:
        cards = json.loads((d / "views/atlas.json").read_text(encoding="utf-8"))["cards"]
        return {c["id"]: c["c"][0].removesuffix(" development") for c in cards}
    except (OSError, ValueError, KeyError, IndexError, TypeError):
        return {}


def _line(r):
    return f"- `{r['premise']}` in `{r['declaration']}`" + (": a conclusion is conditional on it" if r["conclusion_conditional_on_it"] else "")


async def beside(view, development=None):
    """A generated view with the open premises of what it shows; unchanged when there are none."""
    rows = await current()
    if rows is None:
        return dict(view, open_premises="the case bank did not answer, so none are listed")
    if development:
        f, home = F.load()[0], areas()
        rows = [r for r in rows if home.get((f.get(r["declaration"]) or {}).get("module")) == development]
    if not rows:
        return view
    text = ("\n## Premises open in applications to cases\n\nHypotheses that evidence about a situation has still to supply. A proof does not "
            f"settle one. {WHERE}.\n\n" + "\n".join(map(_line, rows[:LISTED])) + (f"\n- and {len(rows) - LISTED} more" if len(rows) > LISTED else "") + "\n")
    key = "view" if development else "landscape"
    return {**view, key: view[key].rstrip("\n") + "\n" + text}


async def of(name):
    """The hypotheses of one declaration that applications leave open."""
    return [{k: v for k, v in r.items() if k != "declaration"} for r in await current() or () if r["declaration"] == name]


async def for_results(res):
    """Say in a search's answer which of its declarations have a premise open in an application."""
    if isinstance(res, dict) and isinstance(res.get("results"), list):
        names = {r.get("name") for r in res["results"] if isinstance(r, dict)}
        got = {}
        for r in await current() or ():
            if r["declaration"] in names:
                got.setdefault(r["declaration"], []).append(r["premise"])
        if got:
            res["open_premises"] = {"of": got, "note": f"hypotheses that evidence about a case has still to supply; {WHERE}"}
