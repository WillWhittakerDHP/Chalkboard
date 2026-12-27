# all partial self-maps on n places: endpoint transfer, trilemma, census of closed states
from itertools import product
def end(f,q):
    seen=set()
    while f[q] is not None:
        if q in seen: return None
        seen.add(q); q=f[q]
    return q
for n in (1,2,3,4):
    S=list(product([None,*range(n)],repeat=n)); bad=0; tested=0; closed=0; acyc_closed=0
    for f in S:
        op={y for y in f if y is not None and f[y] is None}
        cyc=any(end(f,q) is None for q in range(n))
        if any(y is not None for y in f) and not op:
            closed+=1; acyc_closed+= not cyc
        for q in range(n):
            p=end(f,q)
            if p is None: continue
            for o in range(n):
                g=list(f); g[p]=o; e=end(f,o); tested+=1
                if end(g,q)!=(None if e==p else e): bad+=1
    print(n,"states",len(S),"transfer tested",tested,"bad",bad,"closed nonempty",closed,"of these acyclic",acyc_closed)
