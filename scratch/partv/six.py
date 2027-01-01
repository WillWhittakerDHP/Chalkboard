"""Part 1, continued: the six reasons to keep a view (#46), each on its own.  No agents.

    measure(graph, views, budgets, seen)    every target once: what each view had shown by each budget of bytes
    early / complement / reversals / disagree / tolerance      reasons 2, 1, 3, 4, 5
    packets                                 reason 6 cannot be scored here: matched sets of items for a blinded run, nothing more

A view is a `choose` of known.py.  Anything picked by looking (the strongest view, a condition) is picked on one half of the
corpus and reported on the other; `group` keeps relatives, such as one file, in the same half."""
import hashlib, random, known as K


def cut(graph, order, budget):
    out = []
    for n in order:
        budget -= graph[n]["bytes"]
        if budget < 0: break
        out.append(n)
    return out


def measure(graph, views, budgets, targets=None, seen=None):
    """seen: a damaged copy for the views to read; what was needed always comes from `graph`."""
    up, rows, seen = K.users(graph), [], seen or graph
    for t in targets or graph:
        r = graph[t]; barred = K.rests_on(up, t)
        need = {p for p in r["proof"] if p in graph and p not in barred} - set(r["statement"])
        if need:
            v = K.View(seen, seen[t]["statement"], barred)
            rows.append({"target": t, "need": need, "order": {k: cut(graph, K.shown(v, f), budgets[-1]) for k, f in views.items()}})
    return rows


def kept(graph, rows, view, budget):
    return sum(len(r["need"] & set(cut(graph, r["order"][view], budget))) for r in rows)


def halves(rows, group=lambda t: t):
    out = ([], [])
    for r in rows:
        out[hashlib.sha256(str(group(r["target"])).encode()).digest()[0] % 2].append(r)
    return out


def early(graph, rows, views, budgets):
    """2. Needed uses shown by each budget, and how often the first thing shown was needed."""
    return {v: {"by budget": {b: kept(graph, rows, v, b) for b in budgets}, "first was needed": sum(r["order"][v][:1] != [] and r["order"][v][0] in r["need"] for r in rows)}
            for v in views}


def complement(graph, rows, views, budget, group=lambda t: t):
    """1. Half the budget to the strongest view and half to another, against the whole budget to the strongest."""
    pick, test = halves(rows, group)
    best = max(views, key=lambda v: kept(graph, pick, v, budget))
    alone, out = {}, {}
    for r in test: alone[r["target"]] = set(cut(graph, r["order"][best], budget))
    for v in views:
        if v == best: continue
        gain = lose = 0; names = []
        for r in test:
            a = cut(graph, r["order"][best], budget / 2)
            left = budget - sum(graph[n]["bytes"] for n in a)
            mix = {*a, *cut(graph, [n for n in r["order"][v] if n not in a], left)}
            g, l = r["need"] & mix - alone[r["target"]], r["need"] & alone[r["target"]] - mix
            gain, lose = gain + len(g), lose + len(l); names += [(r["target"], n) for n in sorted(g)]
        out[v] = {"gained": gain, "lost": lose, "recovered only by adding it": names}
    return {"strongest": best, "instead of more of it": out}


def reversals(graph, rows, views, budget, condition, group=lambda t: t):
    """3. Where another view leads: found on one half, and whether it still leads on the other."""
    pick, test = halves(rows, group); out = {}
    lead = lambda part: max(views, key=lambda v: kept(graph, part, v, budget))
    top = lead(pick)
    for c in sorted({condition(r["target"]) for r in rows}):
        a, b = ([r for r in half if condition(r["target"]) == c] for half in (pick, test))
        if a and b and (v := lead(a)) != top:
            x, y = kept(graph, b, v, budget), kept(graph, b, top, budget)
            out[c] = {"found for": v, "on the other half": {v: x, top: y}, "holds": x > y, "questions": len(b)}
    return {"leads overall": top, "conditions": out}


def disagree(graph, rows, a, b, budget):
    """4. Needed uses only one of two views shows.  Leads to read, and nothing more."""
    get = lambda r, v: set(cut(graph, r["order"][v], budget))
    return {a: [(r["target"], n) for r in rows for n in sorted(r["need"] & get(r, a) - get(r, b))],
            b: [(r["target"], n) for r in rows for n in sorted(r["need"] & get(r, b) - get(r, a))]}


def damaged(graph, omit=0., add=0., seed=0):
    """A copy for the views to read, with edges left out or made up."""
    r, names, out = random.Random(seed), sorted(graph), {}
    for n in names:
        d = {**graph[n]}
        for k in ("statement", "proof"):
            d[k] = [p for p in d[k] if r.random() >= omit] + [r.choice(names) for _ in d[k] if r.random() < add]
        out[n] = d
    return out


def tolerance(graph, views, budgets, targets=None, rate=.1, seed=0):
    """5. Needed uses shown with a whole index, one with edges missing, and one with edges made up: the two are told apart."""
    worlds = {"whole": None, "edges missing": damaged(graph, omit=rate, seed=seed), "edges made up": damaged(graph, add=rate, seed=seed)}
    return {w: {v: kept(graph, rows, v, budgets[-1]) for v in views} for w, g in worlds.items() for rows in [measure(graph, views, budgets, targets, g)]}


def packets(graph, row, a, b, k, offered, seed=0):
    """6. For one question, k items each of: what view `a` shows next, what only view `b` shows, and eligible others at random, in
    shuffled order.  Who got which stays with the custodian.  Whether an item prompts anything is for an agent and a blind judge."""
    r = random.Random(seed); A, B = row["order"][a], row["order"][b]; common = A[:k]
    sets = {"more of the same": A[k:2 * k], "only the other view": [n for n in B if n not in A][:k]}
    sets["at random"] = r.sample(sorted(set(offered) - set(A) - set(B)), k)
    if any(len(s) < k for s in sets.values()): return None
    return {"common": common, **{n: r.sample(s, k) for n, s in sets.items()}}
