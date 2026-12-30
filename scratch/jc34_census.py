"""Scratch (JC-3.4, Gate B): every family of `dependencies.py every`, each list written with its digest, from whatever
dependencies.load gives (the served edition, or the kept typed references under jc34_local.py).  args: OUTDIR [SHOW]"""
import contextlib
import hashlib
import io
import json
import pathlib
import sys
import time

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402

MASKS = [["--layers", "statement"], ["--layers", "body"], ["--layers", "proof"], ["--layers", "statement,body"],
         ["--layers", "statement,body,proof"], ["--layers", "statement,body,proof", "--direct-only"]]
RUNS = [(f, [*m, *x]) for m in MASKS for f, x in (("single-use", []), ("alike", []), ("together", ["--at-least", "1", "--rows-from", "2"]))] + \
       [("address", ["--depth", "1"]), ("address", ["--depth", "2"])]
out = pathlib.Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
first = True
for family, extra in RUNS:
    tag = "-".join([family, *[x.strip("-").replace(",", "+") for x in extra if x != "--layers"]])
    path, t, buf = out / f"{tag}.jsonl", time.time(), io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            D.main(["--from", str(D.EDITION), "every", family, *extra, "--out", str(path)])
    except SystemExit as e:
        print(json.dumps({"run": tag, "refused": str(e)[:600]}))
        continue
    got = json.loads(buf.getvalue())
    if first:
        print(json.dumps({"of": got.get("of"), "population": got.get("population")}))
        first = False
    hist = got.pop("by_how_many_refer_to_both", None)
    if hist:
        rows = [[int(c), *v] for c, v in hist.items() if c != "columns"]
        got["histogram"] = {"sha256": hashlib.sha256(json.dumps(rows).encode()).hexdigest(), "numbers": len(rows)}
    for k in ("of", "schema", "family", "population", "means", "written"):
        got.pop(k, None)
    if not got.get("why_not"):
        got.pop("why_not", None)
    print(json.dumps({"run": tag, "secs": round(time.time() - t, 1), **got}))
