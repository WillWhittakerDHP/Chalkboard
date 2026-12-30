"""Disposable graph calculations for a single eligible population. No persistence or authority.

A link is a possible dependency, not a claim that all paths execute together. Conditions have
their own plane. Exact exponents are route counts through distinct direct targets. Repeated
occurrences remain available for a separate reading. Unknown targets invalidate a whole row.
"""
from __future__ import annotations

from collections import Counter, defaultdict, deque
from graphlib import CycleError, TopologicalSorter
from math import log2
from random import Random


def invert(edges):
    result = defaultdict(set)
    for child, parents in edges.items():
        for parent in parents:
            result[parent].add(child)
    return result


def closure(seeds, edges):
    reached = set(seeds)
    stack = list(seeds)
    while stack:
        for p in edges.get(stack.pop(), ()):
            if p not in reached:
                reached.add(p)
                stack.append(p)
    return reached


def affected(before, after):
    """Use both graphs so removal and relocation invalidate former users too."""
    changed = {k for k in before.keys() | after.keys() if before.get(k) != after.get(k)}
    def users(graph):
        return invert({k: [edge["target"] for edge in v["edges"]] for k, v in graph.items()})
    return closure(changed, users(before)) | closure(changed, users(after))


def exclusions(all_edges, barred, incomplete):
    """Private policy pass. No witnesses, counts or labels from this pass go into visible scores."""
    users = invert(all_edges)
    unknown = {p for ps in all_edges.values() for p in ps if p not in all_edges}
    reject = closure(barred, users)
    unsure = closure(set(incomplete) | unknown, users)
    return {n: "barred" if n in reject else "unknown" if n in unsure else "eligible" for n in all_edges}


def rows(parents, *, repeated=False, reuse=None):
    """Root first, checking total from the parent recurrence against the exact inclusive row.

    Partial order after a cycle leaves all its consumers undefined. Missing references, including
    those attached to a cycle, do not become roots. The caller invalidates all affected reuse keys.
    """
    sort = TopologicalSorter(parents)
    try:
        sort.prepare()
    except CycleError:
        pass
    out = {}
    while sort.is_active():
        ready = sort.get_ready()
        for n in ready:
            if n not in parents:
                continue
            if reuse is not None and n in reuse:
                out[n] = reuse[n]
                continue
            pp = list(parents[n]) if repeated else sorted(set(parents[n]))
            if any(out.get(p) is None for p in pp):
                continue
            e = Counter({n: 1})
            for p in pp:
                e.update(out[p]["exponents"])
            total = sum(1 + out[p]["score"] for p in pp)
            if total != sum(e.values()) - 1:
                raise ValueError("route counts disagree")
            out[n] = {"score": total, "depth": max((1 + out[p]["depth"] for p in pp), default=0),
                      "exponents": dict(e)}
        sort.done(*ready)
    return {k: out.get(k) for k in parents}


def forward(root, parents):
    """Independent check by distributing paths from the consumer to its prerequisites."""
    group = closure([root], parents)
    if not group <= parents.keys():
        return None
    back = invert({n: set(parents[n]) for n in group})
    todo = deque(n for n in group if not back[n])
    counts = Counter({root: 1})
    seen = set()
    while todo:
        n = todo.popleft()
        seen.add(n)
        for p in set(parents[n]):
            counts[p] += counts[n]
            back[p].remove(n)
            if not back[p]:
                todo.append(p)
    return dict(counts) if seen == group else None


def repair(old, new, prior, plane):
    stale = affected(old, new)
    return rows(plane(new), reuse={k: r for k, r in prior.items() if k not in stale}), stale


def labels(names, prime_of, shuffle=None):
    keys = sorted(set(names))
    values = [prime_of(k) for k in keys]
    if len(set(values)) != len(keys):
        raise ValueError("prime assignment collision")
    if shuffle is not None:
        Random(shuffle).shuffle(values)
    return dict(zip(keys, values, strict=True))


def contrast(a, b, primes):
    """Sparse prime powers. Exclude absent coordinates from positive-only summaries."""
    x, y = Counter(a), Counter(b)
    common, union = x & y, x | y
    return {"membership": len(union), "joint": len(common), "dot": sum(x[k] * y[k] for k in common),
            "gcd": dict(common), "lcm": dict(union), "left": dict(x-y), "right": dict(y-x),
            "x_divides_y": x <= y, "powers": {primes[k]: x[k] for k in x},
            "log2_product": sum(log2(primes[k]) * v for k, v in x.items())}


def stats(e, size):
    if not e or len(e) > size:
        raise ValueError("unknown population")
    n, total, squares = len(e), sum(e.values()), sum(v*v for v in e.values())
    return {"max": max(e.values()), "sum": total, "squares": squares, "positive": n, "zero": size-n,
            "mean_positive": total/n, "mean_padded": total/size, "concentration": squares/(total*total),
            "variance_positive": (squares*n-total**2)/(n*n), "variance_padded": (squares*size-total**2)/(size*size)}


def address(row, primes, p, digits):
    """Low-order digits of the actual product at a fixed prime, without expanding the product."""
    if p not in primes.values() or not 1 <= digits <= 64:
        raise ValueError("choose a registered prime and 1 to 64 digits")
    modulus = p**digits
    residue = 1
    for k, exponent in row.items():
        residue = residue * pow(primes[k], exponent, modulus) % modulus
    out = []
    for _ in range(digits):
        residue, digit = divmod(residue, p)
        out.append(digit)
    return out


def prefix(a, b):
    """A common prefix of all observed digits gives a lower bound on the valuation of the difference."""
    return next((i for i, pair in enumerate(zip(a, b)) if pair[0] != pair[1]), min(len(a), len(b)))


def cuts(population, probes, budget, *, seed=None, sample=None):
    """Experimental adaptive partition. Sample only to choose the next probe. Verify splits on all rows."""
    rng = Random(seed)
    cells = [frozenset(population)]
    pending = set(probes)
    results = []
    while pending and len(results) < budget:
        def split(cell, probe):
            buckets = defaultdict(set)
            for n in cell:
                buckets[probes[probe].get(n, "unknown")].add(n)
            return [frozenset(v) for _, v in sorted(buckets.items())]
        panel = [rng.sample(sorted(cell), min(sample, len(cell))) if sample else cell for cell in cells]
        def cost(probe):
            return sum(len(part)**2 for cell in panel for part in split(cell, probe)), probe
        chosen = min(pending, key=cost)
        pending.remove(chosen)
        exact = [part for cell in cells for part in split(cell, chosen)]
        if len(exact) > len(cells):
            cells = exact
            results.append(chosen)
        if len(cells) == len(population):
            break
    return results, cells
