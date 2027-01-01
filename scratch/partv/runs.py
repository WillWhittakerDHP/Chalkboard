"""Part 2, a handful of agent runs: does the filtered view help in practice?  Suggestive only.

    plan(tasks, hosts, seed)      each task once with the filtered view and once with the ordinary one, by fresh agents, behind codes
    seal(plan, nonce)             published before the first run
    gaps(plan, records)           what is missing or cannot be used; nothing is dropped
    leaks(packet)                 words in a judge's packet that give the view away
    table(plan, records)          every pair, and what may be said of a host
A record: {"code", "outcome", "missed", "unsafe", "model", and the units; None where nobody could see it}."""
import hashlib, json, random, re

VIEWS = ("filtered", "ordinary")
OUTCOMES = ("right", "wrong", "don't know", "failed", "not judged")          # all of them stay in the count
UNITS = ("bytes_shown", "calls", "seconds", "tokens")                       # a host that cannot show a unit leaves it None


def plan(tasks, hosts, seed):
    r, rows = random.Random(seed), []
    for h in hosts:
        t = r.sample(sorted(tasks), len(tasks))
        first = [VIEWS[i % 2] for i in range(len(t) - len(t) % 2)] + [r.choice(VIEWS)] * (len(t) % 2)
        r.shuffle(first)
        rows += [{"host": h, "task": a, "view": v, "turn": int(v != f)} for a, f in zip(t, first) for v in VIEWS]
    return [{**x, "code": f"{c:06x}"} for x, c in zip(rows, r.sample(range(16 ** 6), len(rows)))]


def seal(rows, nonce):
    return hashlib.sha256(json.dumps([nonce, rows], sort_keys=True).encode()).hexdigest()


def gaps(rows, records):
    codes, seen = {x["code"] for x in rows}, [x["code"] for x in records]
    out = [f"{c}: planned, and no record" for c in sorted(codes - set(seen))] + [f"{c}: not in the plan" for c in sorted(set(seen) - codes)]
    out += [f"{c}: recorded twice" for c in sorted({c for c in seen if seen.count(c) > 1})]
    for x in records:
        out += [f"{x['code']}: {k} is not recorded" for k in ("missed", "unsafe", "model", *UNITS) if x.get(k) is None]
        if x.get("outcome") not in OUTCOMES: out.append(f"{x['code']}: outcome is none of {', '.join(OUTCOMES)}")
    return out


def leaks(packet):
    text = json.dumps(packet, ensure_ascii=False).lower()
    return [w for w in (*VIEWS, "filter", "view", "tokens", "bytes", "routing", "mcp", "claude", "codex") if re.search(r"(?<!\w)" + w, text)]


def table(rows, records):
    rec, out = {x["code"]: x for x in records}, {}
    for h in sorted({x["host"] for x in rows}):
        cell = {(x["task"], x["view"]): rec.get(x["code"], {}) for x in rows if x["host"] == h}
        tasks = sorted({t for t, _ in cell}); n = len(tasks)
        get = lambda t, v, k: cell[t, v].get(k)
        pairs = [{"task": t, **{v: {"outcome": get(t, v, "outcome") or "not judged", "missed": get(t, v, "missed"), **{u: get(t, v, u) for u in UNITS}} for v in VIEWS}} for t in tasks]
        count = {v: {o: sum(p[v]["outcome"] == o for p in pairs) for o in OUTCOMES} for v in VIEWS}
        cost, big = {}, {}
        for u in UNITS:
            both = [(p["filtered"][u], p["ordinary"][u]) for p in pairs]
            seen = [(a, b) for a, b in both if a is not None and b is not None]
            cost[u] = {"pairs seen": len(seen), "filtered": sum(a for a, _ in seen), "ordinary": sum(b for _, b in seen)}
            if len(seen) == n and n >= 4:
                a, b = cost[u]["filtered"], cost[u]["ordinary"]
                if 2 * a <= b and sum(x < y for x, y in seen) >= n - 1: big[u] = "at most half"
                if 2 * b <= a and sum(x > y for x, y in seen) >= n - 1: big[u] = "at least double"
        bad = [f"{p['task']}: right with the ordinary view and not with the filtered one" for p in pairs if p["ordinary"]["outcome"] == "right" != p["filtered"]["outcome"]]
        bad += [f"{t}: unsafe with the {v} view" for t in tasks for v in VIEWS if get(t, v, "unsafe")]
        out[h] = {"pairs": pairs, "outcomes": count, "cost": cost, "large differences": big, "look at these first": bad,
                  "may be said": "suggestive only: " + (f"in these {n} pairs the filtered view took " + ", ".join(f"{w} the {u}" for u, w in big.items()) if big else f"no large difference in cost in these {n} pairs")
                  + "; no claim that the two are equally good, and no ground by itself for taking anything away"}
    return out
