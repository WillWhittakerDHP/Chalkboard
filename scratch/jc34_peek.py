"""Scratch: print the facts rows of the names given (keys and shortened values)."""
import json, pathlib, sys
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory" / "consolidation"))
import dependencies as D
want = set(sys.argv[1:])
for line in (D.EDITION.resolve() / "facts" / "facts.jsonl").read_text(encoding="utf-8").splitlines():
    r = json.loads(line)
    if r["name"] in want:
        print(json.dumps({k: (v if len(json.dumps(v)) < 700 else json.dumps(v)[:700] + "…") for k, v in r.items()}, ensure_ascii=False))
