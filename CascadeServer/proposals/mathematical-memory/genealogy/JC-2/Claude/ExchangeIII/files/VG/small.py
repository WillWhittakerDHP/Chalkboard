import itertools,sys
from collections import defaultdict
def solve(n,ops):
    # ops: (map, readbits). shortest list after which unequal states never merge, and equal readings means same behaviour
    mer=set(); ch=True
    P=[(i,j) for i in range(n) for j in range(i)]
    pr=lambda a,b:(max(a,b),min(a,b))
    while ch:
        ch=False
        for p in P:
            if p not in mer and any(f[p[0]]==f[p[1]] or pr(f[p[0]],f[p[1]]) in mer for f,_ in ops): mer.add(p);ch=True
    dis=set();ch=True
    while ch:
        ch=False
        for p in P:
            if p not in dis and any((r>>p[0]^r>>p[1])&1 or (f[p[0]]!=f[p[1]] and pr(f[p[0]],f[p[1]]) in dis) for f,r in ops): dis.add(p);ch=True
    def ok(s):
        for i,j in P:
            (a,c),(b,d)=s[i],s[j]
            if a!=b:
                if pr(a,b) in mer: return False
                if c==d and pr(a,b) in dis: return False
        return True
    def canon(s):
        m={};return tuple((a,m.setdefault(c,len(m))) for a,c in s)
    s=tuple((i,0) for i in range(n));seen={s};cur=[s];d=0
    while True:
        for s in cur:
            if ok(s): return d,len({a for a,_ in s})
        nx=[]
        for s in cur:
            for f,r in ops:
                t=canon([(f[a],(c,r>>a&1)) for a,c in s])
                if t not in seen: seen.add(t);nx.append(t)
        cur=nx;d+=1
C=lambda k:k*(k-1)//2
cost=lambda n,m:sum(C(n)-C(k)+1 for k in range(m+1,n+1))+(m-1)*(n-m)+C(m)
six=[((0,1,2,3,4,5),1)]+[(tuple(map(int,x)),0) for x in ("210345","052134","043215")]
print("six-state example",solve(6,six))
best=defaultdict(int);O=[(f,r) for f in itertools.product(range(3),repeat=3) for r in range(4)]
for k in (1,2):
    for ops in itertools.combinations(O,k):
        d,m=solve(3,ops); best[m]=max(best[m],d)
print("n=3, at most two operations",{m:(best[m],cost(3,m)) for m in best})
import random; random.seed(2)
best=defaultdict(int)
for _ in range(60000):
    ops=[(tuple(random.sample(range(4),4)) if random.random()<.55 else tuple(random.choice([i,random.randrange(4)]) for i in range(4)),random.choice([0,0,1,2,3])) for _ in range(random.choice([2,3]))]
    d,m=solve(4,ops); best[m]=max(best[m],d)
print("n=4 sampled",{m:(best[m],cost(4,m),9) for m in sorted(best)})
