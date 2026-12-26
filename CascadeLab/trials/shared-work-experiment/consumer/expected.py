"""The reference's answer at every checkpoint of every workload, for the consumer to be compared with."""
import importlib.util, json, sys
from pathlib import Path
T = Path(sys.argv[1])
s = importlib.util.spec_from_file_location("reference", T / "reference.py"); R = importlib.util.module_from_spec(s); s.loader.exec_module(R)
out = {}
for f in sorted((T / "workloads").glob("*.json")):
    w = json.loads(f.read_text()); st = R.make(w["initial"], {}); cps = [R.observe(st, "settled")]; ok = {"agreeing": True, "exact": True}
    for op in w["ops"]:
        ok = {k: v and R.lawful(k, st, op) for k, v in ok.items()}
        st = R.apply(st, op); cps.append(R.observe(st, "settled"))
    out[f.stem] = {"initial": w["initial"], "ops": w["ops"], "expected": [c["value"] if c["kind"] == "determination" else None for c in cps], "lawful": ok}
print(json.dumps(out))
