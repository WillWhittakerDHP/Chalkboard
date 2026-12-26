"""Lay the trial down: adapters, workloads (hand-made ones and seeded walks) and TRIAL.json for a package commit."""
import json, random, sys
from pathlib import Path
here, commit = Path(__file__).resolve().parent, sys.argv[1]
T = here / "trial"
ADAPTER = '''import json, os, subprocess
from pathlib import Path


def make(initial, limits):
    return [initial, []]


def apply(state, op):
    return [state[0], state[1] + [op]]


def observe(state, query):
    """The package keeps the state: this replays the requests so far in one process of it."""
    p = subprocess.run(["node", str(Path(os.environ["TRIAL_SOURCE"]) / "serve.mjs")], capture_output=True, text=True, check=True,
                       input=json.dumps({"kind": KIND, "initial": state[0], "ops": state[1], "query": query}))
    v = json.loads(p.stdout)[-1]
    return {"kind": "exclusion", "value": "no settlement"} if "refused" in v else {"kind": "determination", "value": v}
'''
A, B, C = ["a", "g", 15, 30, 0], ["b", "g", 15, 30, 0], ["c", "h", 20, 0, 0]
hand = {
 "remove-the-reporter": ([A, B], [["remove", "a", "g"], ["remove", "b", "g"]]),
 "remove-an-absent-use": ([A, B, C], [["remove", "z", "g"], ["remove", "a", "g"], ["remove", "a", "g"]]),
 "add-the-same-use-again": ([A, C], [["add", *A], ["remove", "a", "g"]]),
 "a-charge-comes-first": ([["a", "g", 15, 30, 0], ["b", "g", 15, 30, 1]], [["remove", "b", "g"], ["add", *B], ["remove", "a", "g"]]),
 "terms-disagree": ([A], [["add", "b", "g", 10, 30, 0], ["remove", "a", "g"]]),
 "move-between-groups": ([A, B], [["add", "a", "h", 20, 0, 0], ["remove", "a", "h"]]),
}
terms = {"g": (15, 30), "h": (20, 0), "k": (0, 45)}
for seed in range(6):                      # three tidy walks (every request exact), three with absent and repeated ones
    r, uses, ops = random.Random(seed), {}, []
    draw = lambda i: [i, (g := r.choice("ghk")), *terms[g], r.randint(0, 1)]
    initial = [draw(i) for i in "abc"]
    uses = {u[0]: u for u in initial}
    for _ in range(14):
        present, absent = sorted(uses), sorted(set("abcdef") - set(uses))
        tidy = seed < 3
        if r.random() < .5 and (absent or not tidy):
            u = draw(r.choice(absent if tidy else "abcdef")); ops.append(["add", *u]); uses[u[0]] = u
        else:
            i = r.choice(present if tidy and present else "abcdef")
            if tidy and not present: continue
            ops.append(["remove", i, uses[i][1] if i in uses else r.choice("ghk")]); uses.pop(i, None)
    hand[f"walk-{seed}"] = (initial, ops)
for n, (i, o) in hand.items():
    (T / "workloads" / f"{n}.json").write_text(json.dumps({"schema": "CASCADELAB-TRIAL-WORKLOAD-1", "initial": i, "ops": o}) + "\n")
src = {"repository": "https://example.invalid/disposable/shared-work", "commit": commit, "checkout": "SHARED_WORK"}
alts = {}
for kind, demands in {"members": ["settled", "totals"], "counts": ["totals", "totals-exact"], "reported": ["totals", "totals-exact"],
                      "composed-all": ["totals", "totals-exact"], "composed-changes": ["totals-agreeing"]}.items():
    f = f"alternatives/{kind}.py"
    (T / f).write_text(f"KIND = {kind!r}\n" + ADAPTER)
    alts[kind] = {"versions": {str(i + 1): {"file": f, "demand": d, "source": src} for i, d in enumerate(demands)}}
base = {"lawful_inputs": "uses with distinct ids", "reads": "the first uses, then each request", "operations": ["add", "remove"],
        "continuations": "after every request", "success": {"by": "equal"}}
dem = lambda st, q, **k: {"statement": st, **base, "query": q, **k}
(T / "TRIAL.json").write_text(json.dumps({"schema": "CASCADELAB-TRIAL-1", "capability": "shared-work", "title": "Shared work while uses come and go",
  "demands": {"totals": dem("minutes and fee of the shared work of the present uses", "totals"),
              "totals-agreeing": dem("the same, where uses of one group agree on its terms", "totals", precondition="agreeing", extends="totals"),
              "totals-exact": dem("the same, where also a removal names a present use and an addition a new one", "totals", precondition="exact", extends="totals"),
              "settled": dem("the totals and which use reports each group", "settled")},
  "reference": {"file": "reference.py"}, "alternatives": alts, "workloads": [f"workloads/{n}.json" for n in hand], "regressions": [], "grounds": [], "limits": "three groups, six ids"}, indent=1))
