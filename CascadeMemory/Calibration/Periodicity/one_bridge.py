"""What uses one way and one back conceal: m declarations in A, n in B, k distinct forward edges, the reverse edge B1 → A1.

    one_bridge.py

Forward edges are pairs (a, b) other than (A1, B1), the inverse of the reverse edge.  For every k-subset the edge list is
joined with itself at equal endpoints, once for the two-edge returns and twice for the three-edge alternating paths, and
the numbers are compared with C(m-1, x) C(n-1, y) C((m-1)(n-1), k-x-y), with x edges into B1, y out of A1, x+y returns
and xy longer paths."""
import collections, itertools
from math import comb


def counts(m, n, k):
    pairs = [(("A", a), ("B", b)) for a in range(m) for b in range(n) if (a, b) != (0, 0)]
    c = collections.Counter()
    for chosen in itertools.combinations(pairs, k):
        edges = [*chosen, (("B", 0), ("A", 0))]
        two = [(e, f) for e in edges for f in edges if e[1] == f[0]]
        three = [(e, f, g) for e, f in two for g in edges if f[1] == g[0]]
        c[len(two), len(three)] += 1
    return c


def formula(m, n, k):
    c = collections.Counter()
    for x in range(m):
        for y in range(n):
            if 0 <= k - x - y <= (m - 1) * (n - 1):
                c[x + y, x * y] += comb(m - 1, x) * comb(n - 1, y) * comb((m - 1) * (n - 1), k - x - y)
    return c


if __name__ == "__main__":
    for m, n, k in [(3, 3, 5), (3, 4, 5), (4, 4, 4), (2, 5, 3)]:
        a, b = counts(m, n, k), +formula(m, n, k)
        assert a == b, (m, n, k)
        print(f"m={m} n={n} k={k}: {sum(a.values())} graphs, {a[0, 0]} without a return;", dict(sorted(a.items())))
    x, y = 2, 3
    print(f"(x,y)=(2,3): {x*y} longer paths; without one entrance {(x-1)*y}, without one exit {x*(y-1)}, without the reverse edge 0")
