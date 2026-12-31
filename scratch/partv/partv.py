"""JC-3.4 Part V: checks shared by the two gated comparisons.  Synthetic and public input only; it launches nothing.

    allocate / commit / verify    a balanced allocation behind opaque codes, committed before anybody is recruited
    problems                      what is wrong with a set of records, before anything is compared
    leaks                         what in a judge's packet could tell the judge the arm
    stop                          whether a stop is justified: no reply still hidden could change the decision
    contrast                      one paired contrast over EVERY assigned pair, with what missing outcomes could do to it
    guesses                       whether judges tell the arms apart
Standard library only.  Arms: ("A","B","C") or ("available","supplied","withheld")."""
import hashlib, itertools, json, math, random, re

ORDERS = list(itertools.permutations(range(3)))
UNITS = ("fresh_tokens", "context_tokens", "calls", "active_seconds")       # cost, each kept apart; None is unknown
NEEDED = ("code", "task", "host", "served_models", "edition", "delivered", "quality", "scored_before_rescue", "stop", *UNITS)
STOPS = ("verified", "abstained", "refused", "budget", "fault")


def digest(x):
    return hashlib.sha256(json.dumps(x, sort_keys=True, ensure_ascii=False).encode()).hexdigest()


def allocate(tasks, hosts, arms, seed):
    """One fresh investigator to each task, host and arm.  All six orders of the arms are used equally often on a host."""
    r, rows = random.Random(seed), []
    for h in hosts:
        t = sorted(tasks); r.shuffle(t)
        orders = [ORDERS[i % 6] for i in range(len(t))]; r.shuffle(orders)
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


def stop(decide, shown, hidden):
    """hidden: {item: every reply still allowed for it, "unknown" and adverse ones included}.  (True, decision, replies checked)
    when the decision is the same whatever they say; else (False, two completions that decide differently, replies checked)."""
    first, n, items = None, 0, sorted(hidden)
    for replies in itertools.product(*(hidden[i] for i in items)):
        n += 1
        got = decide({**shown, **dict(zip(items, replies))})
        if first is None:
            first = (got, replies)
        elif got != first[0]:
            return False, (dict(zip(items, first[1])), dict(zip(items, replies))), n
    return True, first[0] if first else decide(shown), n


def upper(k, n, a=.05):
    """Exact one-sided upper bound of a proportion: k seen in n."""
    if k >= n: return 1.0
    lo, hi = k / n, 1.0
    for _ in range(60):
        p = (lo + hi) / 2
        lo, hi = (p, hi) if sum(math.comb(n, i) * p ** i * (1 - p) ** (n - i) for i in range(k + 1)) > a else (lo, p)
    return hi


def flip(d, draws=2000, seed=0):
    """Two-sided sign-flip p of paired differences, exact to 12 pairs."""
    d = [x for x in d if x is not None]
    if not d: return None
    obs, r = abs(sum(d)) - 1e-12, random.Random(seed)
    signs = list(itertools.product((1, -1), repeat=len(d))) if len(d) <= 12 else [[r.choice((1, -1)) for _ in d] for _ in range(draws)]
    hit = sum(abs(sum(s * x for s, x in zip(q, d))) >= obs for q in signs)
    return hit / len(signs) if len(d) <= 12 else (hit + 1) / (draws + 1)


def contrast(allocation, records, host, new, old, margin):
    """new minus old on one host.  Every assigned pair counts: a run with no verified outcome is a failure in the primary
    reading, and `worst` and `best` say what it could have been.  Cost is compared only once the quality gate is passed, and over
    the same pairs, failures included; nothing is conditioned on both arms having succeeded."""
    rec = {x["code"]: x for x in records}
    cell = {(a["task"], a["arm"]): rec.get(a["code"], {}) for a in allocation if a["host"] == host}
    tasks = sorted({t for t, _ in cell}); n = len(tasks)
    q = lambda t, arm, miss: miss if cell[t, arm].get("quality") is None else int(cell[t, arm]["quality"])
    def loss(mn, mo): return sum(q(t, new, mn) < q(t, old, mo) for t in tasks), sum(q(t, new, mn) > q(t, old, mo) for t in tasks)
    lost, won = loss(0, 0)
    out = {"host": host, "contrast": f"{new}-{old}", "pairs": n, "lost": lost, "won": won, "loss_rate_at_most": round(upper(lost, n), 3),
           "worst_lost_won": loss(0, 1), "best_lost_won": loss(1, 0), "comparable": upper(lost, n) <= margin, "cost": {}}
    for u in UNITS:
        v = [(cell[t, new].get(u), cell[t, old].get(u)) for t in tasks]
        d = [math.log(a / b) for a, b in v if a and b]
        out["cost"][u] = {"pairs": len(d), "unknown": n - len(d), "ratio": round(math.exp(sum(d) / len(d)), 3) if d else None, "p": flip(d)}
    known = [c["ratio"] for c in out["cost"].values() if c["ratio"]]
    out["units_agree"] = len(known) == len(UNITS) and (all(x < 1 for x in known) or all(x > 1 for x in known))
    out["may_say"] = "nothing about cost at comparable quality" if not out["comparable"] else \
        "a cost direction" if out["units_agree"] else "cost by unit only; the units disagree or some are unknown"
    return out


def guesses(right, n, chance=1 / 3):
    """Chance that blind judges would name the arm this often or oftener."""
    return sum(math.comb(n, i) * chance ** i * (1 - chance) ** (n - i) for i in range(right, n + 1))
