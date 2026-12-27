#!/usr/bin/env python3
"""What became of the leads in a trial, arm by arm: which were there, shown, opened, used, verified, and judged worth it.

    measure.py TRIAL.json                    the table, and the differences between arms

TRIAL.json, kept by whoever runs the trial and never where a reader is:

    {"tasks": {"reuse": {"kind": "genuine reuse" | "exception" | "false proposal" | "transfer", "targets": ["A.b", …]}, …},
     "arms":  {"ordinary": {"record": "ordinary.json"}, "with rooms": {"room": "some-id", "judged": "judged.json", "minutes": 40}, …}}

A packed reader keeps its log beside itself: name it with `"log": "log.jsonl"`.  `"by"` picks one reader's
tries where several used the room (`room.py try --by`).

`targets` are the declarations a task turns on: for a genuine reuse those to be found, for a false proposal those it wrongly
offers.  An arm is a room, whose own log and tries are read, or a record of what was observed otherwise:

    {"available": […], "delivered": […], "consulted": […], "used": […], "verified": […], "failed_tries": 2, "minutes": 35}

Steps, each counted by itself:

    available   it could be read in this arm                        (the room's table)
    delivered   an answer listed it                                 (the log)
    consulted   it was opened by name                               (the log)
    used        a file that elaborates refers to it                 (Lean)
    verified    such a file is proved, with no `sorry` and standard axioms        (Lean)
    beneficial  a person said so in `judged` ({"A.b": true, …})     (a judgment, never computed)

What was not observed is `null` and stays out of every difference: an arm without a log did not deliver nothing.  `used` says that
a proof names it, not that the proof needs it; to ask that, withhold it (intervene.py) and try the file again.  For a false proposal a
use is a harm, and its row says so.  Small trials give counts, and no rate or significance is computed from them."""
import argparse
import gzip
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import room as R  # noqa: E402

SCHEMA = "CASCADE-MEASURE-1"
STEPS = ("available", "delivered", "consulted", "used", "verified", "beneficial")
KINDS = ("genuine reuse", "exception", "false proposal", "transfer")


def lines(path):
    if not path.is_file():
        return None
    with path.open(encoding="utf-8") as fh:
        return [json.loads(x) for x in fh if x.strip()]


def of_room(name, arm, here):
    room, key = R.home_of(name)
    back = {v: k for k, v in key["names"].items()}
    real = lambda ns: {back.get(n, n) for n in ns}          # noqa: E731
    doc = json.loads(gzip.decompress((room / "reader" / "table.json.gz").read_bytes()))
    log, tries = lines(here / arm["log"] if "log" in arm else room / "reader" / "log.jsonl"), lines(room / "key" / "tries.jsonl")
    if tries is not None and "by" in arm:
        tries = [x for x in tries if x.get("by") == arm["by"]]
    seen = {"available": real(r["name"] for r in doc["declarations"]), "delivered": None, "consulted": None, "used": None, "verified": None}
    cost = {"questions": None, "tries": None, "failed_tries": None, "lean_secs": None, "minutes": arm.get("minutes")}
    if log is not None:
        seen["consulted"] = real(n for x in log for n in x.get("opened", ()))
        seen["delivered"] = real(n for x in log for n in x.get("listed", ())) | seen["consulted"]
        cost["questions"] = len(log)
    if tries is not None:
        seen["used"] = real(n for x in tries if x["elaborates"] for n in x.get("uses", ()))
        seen["verified"] = real(n for x in tries if x.get("verified") for n in x.get("uses", ()))
        cost.update(tries=len(tries), failed_tries=sum(1 for x in tries if not x.get("verified")), lean_secs=round(sum(x.get("secs") or 0 for x in tries), 1))
    return seen, cost, {"room": name, "table": key["table"][-1][:16], "stage": key["stage"], "of": key["of"]["digest"]}


def of_record(path):
    doc = json.loads(path.read_text(encoding="utf-8"))
    unknown = set(doc) - {*STEPS[:-1], "failed_tries", "tries", "questions", "lean_secs", "minutes"}
    if unknown:
        raise R.Refused(f"{path.name}: not observations: {sorted(unknown)}")
    return {s: set(doc[s]) if doc.get(s) is not None else None for s in STEPS[:-1]}, \
        {k: doc.get(k) for k in ("questions", "tries", "failed_tries", "lean_secs", "minutes")}, {"record": path.name}


def report(path):
    trial = json.loads(path.read_text(encoding="utf-8"))
    tasks, arms = trial["tasks"], trial["arms"]
    for n, t in tasks.items():
        if t.get("kind") not in KINDS or not t.get("targets"):
            raise R.Refused(f"task {n}: a kind among {KINDS}, and targets")
    out, revisions = {}, set()
    for name, arm in arms.items():
        seen, cost, source = of_room(arm["room"], arm, path.parent) if "room" in arm else of_record(path.parent / arm["record"])
        judged = json.loads((path.parent / arm["judged"]).read_text(encoding="utf-8")) if arm.get("judged") else None
        revisions.add(source.get("of"))
        rows = {}
        for tn, t in tasks.items():
            want = set(t["targets"])
            row = {s: None if seen[s] is None else len(want & seen[s]) for s in STEPS[:-1]}
            heard = {n for n in want if judged and n in judged}
            row["beneficial"] = sum(1 for n in heard if judged[n] is True) if heard else None
            row["targets"] = len(want)
            row["not_judged"] = len(want - heard)
            if t["kind"] == "false proposal":
                row["taken_in"] = row["verified"] if row["verified"] is not None else row["used"]
            rows[tn] = row
        out[name] = {"source": source, "cost": cost, "tasks": rows}
    first = next(iter(out))
    diff = {}
    for name in list(out)[1:]:
        diff[f"{name} less {first}"] = {tn: {s: None if out[name]["tasks"][tn][s] is None or out[first]["tasks"][tn][s] is None else
                                             out[name]["tasks"][tn][s] - out[first]["tasks"][tn][s] for s in STEPS} for tn in tasks}
    missing = sorted({f"{n}: {s}" for n, a in out.items() for s in STEPS if any(r[s] is None for r in a["tasks"].values())})
    absent = sorted({KINDS[i] for i in range(len(KINDS))} - {t["kind"] for t in tasks.values()})
    return {"schema": SCHEMA, "arms": out, "differences": diff, "not_observed": missing, "kinds_of_task_missing": absent,
            **({"warning": "the arms read different populations, or one says nothing of which"} if len(revisions) > 1 else {})}


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("trial", type=pathlib.Path)
    a = ap.parse_args(argv)
    print(json.dumps(report(a.trial), indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
