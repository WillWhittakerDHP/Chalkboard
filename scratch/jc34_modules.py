#!/usr/bin/env python3
"""Which declarations of the served edition have no module, a one-part module, or facts that disagree.  Reads only."""
import collections
import json
import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402

g = D.load("edition")
none = [g.names[i] for i, r in enumerate(g.rows) if not r["module"]]
one = collections.Counter(r["module"] for r in g.rows if r["module"] and "." not in r["module"])
home = D.EDITION.resolve()
seen, twice, blank = {}, [], 0
for line in (home / "facts/facts.jsonl").read_bytes().split(b"\n"):
    if not line.strip():
        continue
    r = json.loads(line)
    blank += not (isinstance(r.get("module"), str) and r["module"].strip())
    was = seen.setdefault(r["name"], r)
    if was is not r:
        twice.append([r["name"], [was.get(k) != r.get(k) for k in ("module", "file", "tier", "kind")]])
heads = collections.Counter(n.split(".")[0] for n in g.names)
print(json.dumps({"declarations": len(g.names), "facts_rows": len(seen) + len(twice), "without_a_module": len(none), "examples": none[:12],
                  "one_part_modules": one.most_common(8), "rows_with_a_blank_module": blank, "names_with_two_rows": len(twice),
                  "two_rows_examples": twice[:6], "first_parts_of_names": heads.most_common(8), "about_limits": g.about.get("limits"),
                  "gaps": g.about.get("gaps")}, indent=1))
