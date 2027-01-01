"""Part 1, no agents: what would an automatic filter have hidden?

    audit(graph, choose)     every declaration in turn: would the filter have shown what its proof is known to use, and how many
                             bytes would a reader have been given?
    peeks(graph, choose)     does the filter look at the answer?  Then the audit means nothing.
    replay(graph, choose, c) the discoveries already made, {declaration or question: what led to it}

graph: {name: {"statement": [names], "proof": [names], "bytes": size when shown}}; "proof" holds the body of a definition too.
choose(view) -> names in the order shown.  A view is what is known BEFORE the answer: `asked` (what the statement mentions),
`offered` (every other declaration that does not rest on the target) and `row(name)` (statement, proof and bytes of an offered
one).  The target's own proof, the target, and whatever rests on it are not there.
A use that is hidden is a lead: another proof may do without it.  Only Lean can say that one does."""
import collections, random


class View:
    def __init__(self, graph, asked, barred):
        self._g, self._barred, self.asked = graph, barred, tuple(asked)

    def __contains__(self, n): return n in self._g and n not in self._barred

    @property
    def offered(self): return (n for n in self._g if n not in self._barred)

    def row(self, n):
        if n not in self: raise KeyError(f"{n} is not offered")
        return self._g[n]


def users(graph):
    out = collections.defaultdict(set)
    for n, r in graph.items():
        for p in (*r["statement"], *r["proof"]):
            out[p].add(n)
    return out


def rests_on(up, n):
    """n and everything that rests on it: later than the question, so never offered."""
    seen, todo = {n}, [n]
    while todo:
        for m in up.get(todo.pop(), ()):
            if m not in seen: seen.add(m); todo.append(m)
    return seen


def shown(view, choose):
    got = list(choose(view))
    if len(set(got)) != len(got) or any(n not in view for n in got):
        raise ValueError("the filter showed something twice, or something it was not offered")
    return got


def audit(graph, choose, targets=None):
    up, rows, total = users(graph), [], sum(r["bytes"] for r in graph.values())
    for t in targets or graph:
        r, barred = graph[t], rests_on(up, t)
        need = {p for p in r["proof"] if p in graph and p not in barred} - set(r["statement"])
        v = View(graph, r["statement"], barred)
        got = shown(v, choose)
        rows.append({"target": t, "needed": len(need), "hidden": sorted(need - set(got)), "last": max((got.index(p) + 1 for p in need & set(got)), default=0),
                     "shown": len(got), "bytes": sum(graph[n]["bytes"] for n in got), "offered_bytes": total - sum(graph[n]["bytes"] for n in barred)})
    return rows


def summary(rows):
    ask = [r for r in rows if r["needed"]]
    lost = [r for r in ask if r["hidden"]]
    b = sorted(r["bytes"] for r in rows)
    return {"looked at": len(rows), "nothing needed beyond the statement": len(rows) - len(ask), "everything needed was shown": len(ask) - len(lost),
            "something needed was hidden": len(lost), "needed uses": sum(r["needed"] for r in ask), "needed uses hidden": sum(len(r["hidden"]) for r in lost),
            "all of them hidden": sum(len(r["hidden"]) == r["needed"] for r in lost), "bytes shown, middle": b[len(b) // 2] if b else 0,
            "bytes shown, largest": b[-1] if b else 0, "share of what was offered": sum(r["bytes"] for r in rows) / (sum(r["offered_bytes"] for r in rows) or 1)}


def peeks(graph, choose, targets=None, seed=0):
    """Targets for which the choice changes when only the target's proof is replaced: it must not."""
    r, names, bad, up = random.Random(seed), sorted(graph), [], users(graph)
    for t in targets or names:
        barred = rests_on(up, t)
        other = {**graph, t: {**graph[t], "proof": r.sample(names, min(3, len(names)))}}
        a, b = (shown(View(g, graph[t]["statement"], barred), choose) for g in (graph, other))
        if a != b: bad.append(t)
    return bad


def replay(graph, choose, cases):
    """cases: {question: (what its statement mentions, what led to the discovery, what was made afterwards)}.  These cases are known to
    us, so they can show a filter to be bad; they cannot show it to be good."""
    up, out = users(graph), {}
    for q, (asked, led, after) in cases.items():
        barred = set().union(*(rests_on(up, a) for a in after)) if after else set()
        got = shown(View(graph, asked, barred), choose)
        out[q] = {"kept": [p for p in led if p in got], "hidden": [p for p in led if p not in got and p not in barred], "not there then": [p for p in led if p in barred]}
    return out


def same_size(graph, choose, seed=0):
    """A control: as many names as `choose` shows, drawn at random."""
    def draw(view): return random.Random(f"{seed}{view.asked}").sample(sorted(view.offered), len(list(choose(view))))
    return draw
