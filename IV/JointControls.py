"""Finite checks for the flat/single-source-per-bearer fragment only.
Each mode is a *set* of ordered pairs, as in List membership and disjointness.
"""
from itertools import product,combinations
from functools import cache
def modes(ambient):
    return [frozenset(es) for k in range(len(ambient)+1) for es in combinations(ambient,k)]
@cache
def reach(E,a,x,l):
    seen={a}
    for _ in range(l):
        seen |= {v for u,v in E if u in seen}
    return x in seen
def joint(E,a,b,x,l):
    return [(F,G) for F,G in product(modes(E),repeat=2) if F.isdisjoint(G) and reach(F,a,x,l) and reach(G,b,x,l)]
# fan n has two bearers, both held at vertex 1.
for n in (1,2):
    E=frozenset(e for i in range(2,2+n) for e in [(1,i),(i,0)])
    single=sum(reach(F,1,0,2) for F in modes(E))
    pairs=joint(E,1,1,0,2)
    print('fan',n,'single modes',single,'disjoint ordered pairs',len(pairs))
    assert (single,len(pairs))=={1:(1,0),2:(7,2)}[n]
    if n==1:
        assert not joint(E,1,1,0,6)
        assert reach(E,1,0,2) and not E.isdisjoint(E)
    else:
        assert not joint(E-{(1,3)},1,1,0,2)
# Separate bearers with unequal path lengths 1 and 2. Both orders matter.
E=frozenset({(1,0),(2,3),(3,0)})
for a,b in [(1,2),(2,1)]:
    assert not joint(E,a,b,0,1) and joint(E,a,b,0,2)
print('unequal paths: max=2 works, min=1 fails in both orders')
# Zero-length reach needs no edges. Diagonal/self-use does not always fail.
assert joint(frozenset(),0,0,0,0)
# All disjoint mode pairs over 3 vertices (no loops); two organizations with different
# bearer assignments may realize the same pair of sources. Shared vertex is allowed.
arcs=[(u,v) for u in range(3) for v in range(3) if u!=v]
count=0
for which in product(range(3),repeat=len(arcs)):
    F,G=[frozenset(e for e,m in zip(arcs,which) if m==t) for t in [1,2]]
    for a,b,x,i,j in product(range(3),repeat=5):
        if reach(F,a,x,i) and reach(G,b,x,j):
            count+=1
            k=max(i,j)
            assert reach(F,a,x,k) and reach(G,b,x,k)
print(count,'positive disjoint instances kept both witnesses at max')
