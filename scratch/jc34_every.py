#!/usr/bin/env python3
"""Every family of `dependencies.py every` over the served edition, each list written under .work/ with its digest.
Also: is the served graph the one the edition's record names?  Reads only."""
import contextlib
import hashlib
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
AGGREGATE = []
MASKS = [["--layers", "statement"], ["--layers", "body"], ["--layers", "proof"], ["--layers", "statement,body"],
         ["--layers", "statement,body,proof"], ["--layers", "statement,body,proof", "--direct-only"]]
RUNS = [(f, [*m, *x]) for m in MASKS for f, x in (("single-use", []), ("alike", []), ("together", ["--at-least", "1", "--rows-from", "2"]))] + \
       [("address", ["--depth", "1"]), ("address", ["--depth", "2"])]


def differ(a, b, show):
    """What two editions' lists do not share, family by family: the rows a change made and the rows it removed."""
    for one in sorted((OUT / a).glob("*.jsonl")):
        other = OUT / b / one.name
        if not other.is_file():
            continue
        x, y = set(one.read_text().splitlines()), set(other.read_text().splitlines())
        print(json.dumps({"list": one.stem, a: len(x), b: len(y), "only_in_" + a: len(x - y), "only_in_" + b: len(y - x)}))
        for tag, rows in (("-", sorted(x - y)), ("+", sorted(y - x))):
            for line in rows[:show]:
                print("   ", tag, line[:330])


def main():
    if len(sys.argv) > 1 and sys.argv[1] == "diff":
        return differ(sys.argv[2], sys.argv[3], int(sys.argv[4]) if len(sys.argv) > 4 else 6)
    home = D.EDITION.resolve()
    if len(sys.argv) > 1 and sys.argv[1] == "editions":    # what stands beside the served one
        for d in sorted(home.parent.iterdir()):
            try:
                doc = json.loads((d / "EDITION.json").read_text())
            except (OSError, ValueError):
                continue
            print(json.dumps({"edition": d.name, "revision": str(doc.get("revision"))[:12], "built_at": doc.get("built_at"),
                              "graph": bool((doc.get("stages") or {}).get("graph", {}).get("output")), "served": d == home}))
        return
    want = sys.argv[3] if len(sys.argv) > 3 else ""
    if want:                                              # another edition that is still there, by the start of its revision
        home = next(d for d in sorted(home.parent.iterdir()) if (d / "EDITION.json").is_file()
                    and str(json.loads((d / "EDITION.json").read_text()).get("revision")).startswith(want))
    doc = json.loads((home / "EDITION.json").read_text())
    said = ((doc.get("stages") or {}).get("graph") or {}).get("output")
    print(json.dumps({"edition": home.name, "revision": doc.get("revision"), "record_names_graph": said,
                      "graph_here": refresh.output_digest("graph", [home / "graph"])}))
    for f in OUT.glob("*.jsonl"):                         # lists of an earlier form of the rows: not comparable
        f.unlink()
    out = OUT / str(doc.get("revision"))[:9]
    print(json.dumps({"lists_in": out.name, "kept": sorted(x.name for x in OUT.iterdir() if x.is_dir())}))
    show = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    only = sys.argv[2] if len(sys.argv) > 2 and sys.argv[2] != "all" else ""
    for family, extra in RUNS:
        if only and family != only:
            continue
        tag = "-".join([family, *[x.strip("-").replace(",", "+") for x in extra if x != "--layers"]])
        path = out / f"{tag}.jsonl"
        t, buf = time.time(), io.StringIO()
        try:
            with contextlib.redirect_stdout(buf):
                D.main(["--from", str(home), "every", family, *extra, "--out", str(path)])
        except SystemExit as e:
            print(json.dumps({"run": tag, "refused": str(e)[:600]}))
            continue
        got = json.loads(buf.getvalue())
        got.pop("means", None)
        got["written"] = path.name
        if not AGGREGATE:                                     # the identity once, then each run's own numbers
            print(json.dumps({"of": got.get("of"), "population": got.get("population")}))
            AGGREGATE.append(1)
        hist = got.pop("by_how_many_refer_to_both", None)
        if hist:                                              # the exact table has its own digest; its ends are shown
            rows = [[int(c), *v] for c, v in hist.items() if c != "columns"]
            got["histogram"] = {"sha256": hashlib.sha256(json.dumps(rows).encode()).hexdigest(), "numbers": len(rows),
                                "first": rows[:6], "most": rows[-1]}
        for k in ("of", "schema", "family", "population", "why_not"):
            got.pop(k, None) if k != "why_not" or not got.get(k) else None
        print(json.dumps({"run": tag, "secs": round(time.time() - t, 1), **got}))
        for line in path.read_text().splitlines()[:show]:
            print("   ", line[:400])


if __name__ == "__main__":
    main()
