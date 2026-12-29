#!/usr/bin/env python3
"""Every family of `dependencies.py every` over the served edition, each list written under .work/ with its digest.
Also: is the served graph the one the edition's record names?  Reads only."""
import contextlib
import io
import json
import pathlib
import sys
import time

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402
import refresh  # noqa: E402

OUT = REPO / ".work" / "jc34-every"
RUNS = [("single-use", []), ("alike", []), ("alike", ["--layers", "statement"]), ("alike", ["--layers", "statement,body"]),
        ("together", ["--at-least", "2"]), ("together", ["--at-least", "3"]), ("together", ["--at-least", "5"]),
        ("together", ["--at-least", "2", "--layers", "statement"]), ("address", ["--depth", "1", "--show", "4"]), ("address", ["--depth", "2", "--show", "4"])]


def main():
    home = D.EDITION.resolve()
    doc = json.loads((home / "EDITION.json").read_text())
    said = ((doc.get("stages") or {}).get("graph") or {}).get("output")
    print(json.dumps({"edition": home.name, "revision": doc.get("revision"), "record_names_graph": said,
                      "graph_here": refresh.output_digest("graph", [home / "graph"])}))
    show = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    only = sys.argv[2] if len(sys.argv) > 2 else ""
    for family, extra in RUNS:
        if only and family != only:
            continue
        tag = "-".join([family, *[x.strip("-").replace(",", "+") for x in extra]])
        path = OUT / f"{tag}.jsonl"
        t, buf = time.time(), io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                D.main(["--from", "edition", "every", family, *extra, "--out", str(path)])
        except SystemExit as e:
            print(json.dumps({"run": tag, "refused": str(e)[:600]}))
            continue
        got = json.loads(buf.getvalue())
        got.pop("means", None)
        got["written"] = path.name
        print(json.dumps({"run": tag, "secs": round(time.time() - t, 1), **got}))
        for line in path.read_text().splitlines()[:show]:
            print("   ", line[:400])


if __name__ == "__main__":
    main()
