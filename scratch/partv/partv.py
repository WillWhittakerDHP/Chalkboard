"""JC-3.4 Part V: checks shared by the two gated comparisons.  Synthetic and public input only; it launches nothing.

    allocate / commit / verify    a balanced allocation behind opaque codes, committed before anybody is recruited
    problems                      what is wrong with a set of records, before anything is compared
    leaks                         what in a judge's packet could tell the judge the arm
    stop                          whether a stop is justified: no reply still feasible could change the proposed action
    contrast                      one paired contrast over EVERY assigned pair: quality first, then total cost over the same pairs
    guesses                       whether judges tell the arms apart
Standard library only.  Arms: ("A","B","C") or ("available","supplied","withheld")."""
import hashlib, itertools, json, math, random, re

ORDERS = list(itertools.permutations(range(3)))
UNITS = ("fresh_tokens", "context_tokens", "calls", "active_seconds")       # cost, each kept apart; None is unknown
NEEDED = ("code", "task", "host", "served_models", "edition", "delivered", "quality", "unsafe", "scored_before_rescue", "stop", *UNITS)
STOPS = ("verified", "abstained", "refused", "budget", "fault")


def digest(x):
    return hashlib.sha256(json.dumps(x, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def allocate(tasks, hosts, arms, seed):
    """One fresh investigator to each task, host and arm.  All six orders of the arms are used equally often on a host; what is
    left over after whole sixes is drawn at random, so that no arm is favoured with the first turn."""
    r, rows = random.Random(seed), []
    for h in hosts:
        t = sorted(tasks); r.shuffle(t)
        orders = ORDERS * (len(t) // 6) + r.sample(ORDERS, len(t) % 6); r.shuffle(orders)
        for task, order in zip(t, orders):
            rows += [{"task": task, "host": h, "arm": arms[a], "turn": k} for k, a in enumerate(order)]
    codes = r.sample(range(16 ** 6), len(rows))
    return [{**row, "code": f"{c:06x}"} for row, c in zip(rows, codes)]


def commit(allocation, nonce):
    """Public before recruitment.  The nonce stays with the custodian: without it a small allocation could be guessed."""
    return digest([nonce, allocation])


def verify(allocation, nonce, public):
    return commit(allocation, nonce) == public


def problems(allocation, records):
    by, out = {r["code"]: r for r in allocation}, []
    seen = [x.get("code") for x in records]
    out += [f"{c}: recorded twice" for c in sorted({c for c in seen if seen.count(c) > 1}, key=str)]
    out += [f"{c}: assigned and not reported" for c in by if c not in seen]
    for x in records:
        c = x.get("code")
        if c not in by:
            out.append(f"{c}: never assigned"); continue
        out += [f"{c}: no field {k}" for k in NEEDED if k not in x]
        out += [f"{c}: {k} differs from the allocation" for k in ("task", "host") if x.get(k) != by[c][k]]
        out += [f"{c}: {k} is 0; write null when it was not observed" for k in ("fresh_tokens", "context_tokens", "active_seconds") if x.get(k) == 0]
        if not x.get("served_models"):
            out.append(f"{c}: the model that answered each turn is not recorded (the configured one is not evidence)")
        if x.get("stop") not in STOPS:
            out.append(f"{c}: stop is none of {', '.join(STOPS)}")
        if x.get("quality") is not None and x.get("scored_before_rescue") is not True:
            out.append(f"{c}: not scored before rescue")
        if by[c]["arm"] == "supplied" and x.get("delivered") is not True:
            out.append(f"{c}: supplied, and delivery before the decision is not verified")
    ed = {(x.get("host"), x.get("task"), x.get("edition")) for x in records}
    out += [f"{h}/{t}: arms read different editions" for h, t in sorted({(h, t) for h, t, _ in ed}, key=str) if len({e for a, b, e in ed if (a, b) == (h, t)}) > 1]
    return out


def leaks(packet, arms, material=(), n=5):
    """Words of a judge's packet that name an arm, a tool route or a cost, or repeat the optional guidance (n words running)."""
    text = json.dumps(packet, ensure_ascii=False).lower()
    named = [w for w in (*arms, "arm", "guidance", "supplied", "withheld", "tokens", "calls", "mcp", "routing", "guide(") if len(w) > 1
             and re.search(r"(?<!\w)" + re.escape(w.lower()), text)]
    words = lambda s: re.findall(r"\w+", s.lower())
    grams = lambda s: {tuple(w[i:i + n]) for w in [words(s)] for i in range(len(w) - n + 1)}
    return named + [" ".join(g) for g in sorted(grams(text) & set().union(*map(grams, material), set()))]


def stop(decide, proposed, shown, hidden, feasible=lambda replies: True):
    """May a mechanical rule stop with the action `proposed`?  hidden: {item: every reply it may still give, "unknown" among them}.
    feasible: which replies can occur together.  Returns (verdict, why, feasible completions looked at); verdict is
    "warranted", "not warranted" (why: a completion that calls for something else) or "unproved" (coverage is missing)."""
    items = sorted(hidden)
    for i in items:
        if not hidden[i] or "unknown" not in hidden[i]:
            return "unproved", f"{i}: " + ("no reply is listed" if not hidden[i] else "the reply `unknown` is not covered"), 0
    n = 0
    for replies in itertools.product(*(hidden[i] for i in items)):
        told = dict(zip(items, replies))
        if feasible(told):
            n += 1
            if (got := decide({**shown, **told})) != proposed:
                return "not warranted", (told, got), n
    return ("warranted", proposed, n) if n else ("unproved", "no completion is feasible", 0)


def upper(k, n, a=.05):
    """Exact one-sided upper bound of a proportion: k seen in n."""
    if k >= n: return 1.0
    lo, hi = k / n, 1.0
    for _ in range(60):
        p = (lo + hi) / 2
        lo, hi = (p, hi) if sum(math.comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(k + 1)) > a else (lo, p)
    return hi


def net(lost, won, n, z=1.645):
    """One-sided 95% upper bound of the net loss rate, (lost - won) / n, over independent pairs (Agresti and Min).  rules_test.py
    gives its real error, near 7% where there are few pairs.  The bound of `lost` alone fails an arm for its own bad luck."""
    b, c, m = lost + .5, won + .5, n + 2
    return (b - c) / m + z * math.sqrt(b + c - (b - c) ** 2 / m) / m


def flip(d, draws=2000, seed=0):
    """Two-sided sign-flip p of a sum of paired differences, exact to 12 pairs."""
    d = [x for x in d if x is not None]
    if not d: return None
    obs, r = abs(sum(d)) - 1e-12, random.Random(seed)
    signs = list(itertools.product((1, -1), repeat=len(d))) if len(d) <= 12 else [[r.choice((1, -1)) for _ in d] for _ in range(draws)]
    hit = sum(abs(sum(s * x for s, x in zip(q, d))) >= obs for q in signs)
    return hit / len(signs) if len(d) <= 12 else (hit + 1) / (draws + 1)


def contrast(allocation, records, host, new, old, margin, floor):
    """new minus old on one host, over every assigned pair.  A run without a verdict is a failure in the primary reading; the gate is
    read on the worst case, where every missing verdict goes against `new`.  Cost is the total over the same pairs, failures
    included, and a unit with a gap has no total."""
    rec = {x["code"]: x for x in records}
    cell = {(a["task"], a["arm"]): rec.get(a["code"], {}) for a in allocation if a["host"] == host}
    tasks = sorted({t for t, _ in cell}); n = len(tasks)
    q = lambda t, arm, miss=0: miss if cell[t, arm].get("quality") is None else int(cell[t, arm]["quality"])
    def moved(mn, mo): return sum(q(t, new, mn) < q(t, old, mo) for t in tasks), sum(q(t, new, mn) > q(t, old, mo) for t in tasks)
    share = {arm: sum(q(t, arm) for t in tasks) / n for arm in (new, old)}
    worst = moved(0, 1)
    out = {"host": host, "contrast": f"{new}-{old}", "pairs": n, "verified": share, "lost_won": moved(0, 0), "worst_lost_won": worst,
           "best_lost_won": moved(1, 0), "missing": {arm: sum(cell[t, arm].get("quality") is None for t in tasks) for arm in (new, old)},
           "net_loss_at_most": round(net(*worst, n), 3), "gross_loss_at_most": round(upper(worst[0], n), 3),
           "unsafe": sum(cell[t, a].get("unsafe") is not False for t in tasks for a in (new, old))}
    out["comparable"] = min(share.values()) >= floor and out["net_loss_at_most"] <= margin and not out["unsafe"]
    cost = out["cost"] = {}
    for u in UNITS:
        v = [(cell[t, new].get(u), cell[t, old].get(u)) for t in tasks]
        gaps = sum(a is None or b is None for a, b in v)
        d = None if gaps else [a - b for a, b in v]
        cost[u] = {"gaps": gaps, "new": None if gaps else sum(a for a, _ in v), "old": None if gaps else sum(b for _, b in v), "p": flip(d) if d else None}
    way = {None if c["gaps"] else (c["new"] > c["old"]) - (c["new"] < c["old"]) for c in cost.values()}
    one = len(way) == 1 and way <= {1, -1}
    out["may_say"] = ("nothing about cost at comparable quality" if not out["comparable"] else
                      "cost by unit only: a unit has a gap, a tie, or points the other way" if not one else
                      "these runs cost " + ("more" if way == {1} else "less") + " in every unit" +
                      (", beyond chance" if all(c["p"] <= .05 for c in cost.values()) else ", and that much happens by chance: no wider claim"))
    return out


def guesses(right, n, chance=1 / 3):
    """Chance that blind judges would name the arm this often or oftener."""
    return sum(math.comb(n, i) * chance ** i * (1 - chance) ** (n - i) for i in range(right, n + 1))
