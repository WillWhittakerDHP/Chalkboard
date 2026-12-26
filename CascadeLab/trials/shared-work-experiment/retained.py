"""What has to survive, for given requests and a given question, on a small complete domain: the coarsest partition of
the states that later requests and the question cannot tell apart (partition refinement), against candidate summaries.
A summary suffices exactly when states it equates lie in one class. Reported beside it: how many pairs look alike now
and part later, and a shortest sequence of requests that parts one."""
import importlib.util, itertools, json, sys
from collections import deque
from pathlib import Path
T = Path(sys.argv[1])
s = importlib.util.spec_from_file_location("reference", T / "reference.py"); R = importlib.util.module_from_spec(s); s.loader.exec_module(R)
key = lambda v: json.dumps(v, sort_keys=True)
IDS, TERMS = "abc", [("g", 15, 30), ("h", 20, 0)]
USES = [(i, *t, p) for i in IDS for t in TERMS for p in (0, 1)]
states = [tuple(u for u in c if u) for c in itertools.product(*[[None] + [u for u in USES if u[0] == i] for i in IDS])]
S = {st: R.make([list(u) for u in st], {}) for st in states}
back = lambda uses: tuple(uses[i] for i in IDS if i in uses)
groups = lambda st: sorted({u[1] for u in st})
SUMMARIES = {"the answer alone": None,
  "counts per group": lambda st: [(g, sum(u[1] == g for u in st)) for g in groups(st)],
  "ids per group": lambda st: sorted((u[0], u[1]) for u in st),
  "ids per group and the reporting use": lambda st: (sorted((u[0], u[1]) for u in st), R.observe(S[st], "settled")["value"]["owners"]),
  "ids per group and priorities": lambda st: sorted((u[0], u[1], u[4]) for u in st)}
SETTINGS = {"any removal": (lambda st: [["remove", i] for i in IDS]),
  "a removal of a present use, told its group only": None,
  "any removal, any addition": (lambda st: [["remove", i] for i in IDS] + [["add", *u] for u in USES])}
out = {}
for query in ("totals", "settled"):
    for name, ops in SETTINGS.items():
        ask = {st: key(R.observe(S[st], query)) for st in states}
        if ops is None:            # the request says "one of group g has gone"; which one is not told, so all that could have
            step = {st: {g: sorted({back(R.apply(S[st], ["remove", u[0]])) for u in st if u[1] == g}) for g in "gh"} for st in states}
        else:
            step = {st: {key(o): [back(R.apply(S[st], o))] for o in ops(st)} for st in states}
        cls = {st: ask[st] for st in states}; n = 0
        while len(set(cls.values())) != n:
            n = len(set(cls.values()))
            sig = {st: (cls[st], tuple((o, tuple(sorted({cls[x] for x in to}))) for o, to in sorted(step[st].items()))) for st in states}
            ids = {v: str(i) for i, v in enumerate(sorted(set(sig.values())))}; cls = {st: ids[sig[st]] for st in states}
        row = {}
        for label, f in SUMMARIES.items():
            by = {}
            for st in states: by.setdefault(ask[st] if f is None else key(f(st)), []).append(st)
            bad = [(a, b) for v in by.values() for a, b in itertools.combinations(v, 2) if cls[a] != cls[b]]
            r = {"suffices": not bad}
            if bad:
                now_alike = [(a, b) for a, b in bad if ask[a] == ask[b]]
                r["pairs_alike_now_that_part_later"] = len(now_alike)
                if now_alike and ops:
                    best = None
                    for a, b in now_alike:
                        q, seen = deque([(a, b, ())]), {(a, b)}
                        while q:
                            x, y, path = q.popleft()
                            if best and len(path) >= len(best[2]): break
                            if ask[x] != ask[y]: best = (a, b, path); break
                            for o in step[x]:
                                z = (step[x][o][0], step[y][o][0])
                                if z not in seen: seen.add(z); q.append((*z, (*path, json.loads(o))))
                        if best and len(best[2]) == 1: break
                    r["for_example"] = {"states": best[:2], "then": best[2]}
            row[label] = r
        out[f"{query}; {name}"] = {"states": len(states), "answers_now": len(set(ask.values())), "classes": n, "summaries": row}
print(json.dumps(out, indent=1))
