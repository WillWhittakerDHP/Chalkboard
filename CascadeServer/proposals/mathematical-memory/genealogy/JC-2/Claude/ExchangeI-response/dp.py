"""m groups of two worlds. S names a group (false in every other group). L_i names one of the two worlds of group i (false only at the other one).
A world is excluded after k+1 false reports. Stop when no group is left whole. Exact worst-case adaptive cost by dynamic programming; exact fixed cost by search."""
import sys,itertools
from functools import lru_cache
sys.setrecursionlimit(10**6)
def adaptive(m,k):
    K=k+1
    def canon(e): return tuple(sorted(tuple(sorted(g)) for g in e))
    whole=lambda e:any(g[1]<K for g in e)   # g sorted: both alive iff the larger count < K
    @lru_cache(None)
    def v(e):
        if not whole(e): return 0
        best=10**9
        o=[]                                # S
        for r in range(m):
            o.append(canon([g if j==r else tuple(min(K,x+1) for x in g) for j,g in enumerate(e)]))
        opts=[o]
        for i in range(m):
            if e[i][1]<K: opts.append([canon([g if j!=i else (g[0]+(c==0),g[1]+(c==1)) for j,g in enumerate(e)]) for c in(0,1)])
        for o in opts:
            if any(x==e for x in o): continue
            best=min(best,1+max(v(x) for x in o))
        return best
    return v(canon([(0,0)]*m))
def fixed(m,k):
    # x copies of S and y_i of L_i: the adversary keeps group i whole iff it can hold both worlds at <=k
    best=None
    for n in range(1,m*(2*k+1)+2):
        for y in itertools.combinations_with_replacement(range(n+1),m):
            if sum(y)<=n and all(z>=2*k+1 for z in y): return n
for m in(1,2,3,4):
    print('groups',m,[(k,'adaptive',adaptive(m,k),'fixed',fixed(m,k)) for k in range(0,6 if m<4 else 4)])
