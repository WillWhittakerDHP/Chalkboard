# shared vs separate lie budgets: one bit per case, direct queries, at most L lies.
from functools import cache
def cost(start,goal,nq):
    # state: dict world->set of remaining lies, as frozenset of (world,left)
    @cache
    def win(st,n):
        if goal(frozenset(w for w,_ in st)): return True
        if n==0: return False
        for q in range(nq):
            good=True
            for o in (0,1):
                nxt=set()
                for w,l in st:
                    l=list(l)
                    if w[q]!=o:
                        k=q if len(l)>1 else 0
                        l[k]-=1
                        if l[k]<0: continue
                    nxt.add((w,tuple(l)))
                if nxt and not win(frozenset(nxt),n-1): good=False;break
            if good: return True
        return False
    n=0
    while not win(start,n): n+=1
    return n
one=lambda s:len(s)==1
for L in (0,1,2):
    W1=[(0,),(1,)]; W2=[(a,b) for a in (0,1) for b in (0,1)]
    print(L,'single',cost(frozenset((w,(L,)) for w in W1),one,1),
      'pair, own budgets',cost(frozenset((w,(L,L)) for w in W2),one,2),
      'pair, shared budget',cost(frozenset((w,(L,)) for w in W2),one,2))
