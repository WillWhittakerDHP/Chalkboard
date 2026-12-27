import itertools as I
# 1: worst shortest distinguishing word, 1 action (all maps), all answers
for n in range(1,6):
    worst={}
    for q in I.product(range(n),repeat=n):
        k=len(set(q))
        if any(q[i]>max(q[:i],default=-1)+1 for i in range(n)): continue
        for f in I.product(range(n),repeat=n):
            for a in range(n):
                for b in range(a):
                    x,y=a,b
                    for t in range(n*n+1):
                        if q[x]!=q[y]: worst[k]=max(worst.get(k,0),t);break
                        x,y=f[x],f[y]
    print('single',n,worst)
# 2: multi-valued answers: longest shortest word turning a pair incompatible, arbitrarily many actions.
# graph G=set of compatible pairs. A distance function d on pairs is achievable iff
# each compatible pair p with d=m>0 finite has a map sending p to d=m-1 and every pair r to singleton or d(r')>=d(r)-1.
def best(n):
    P=[frozenset(p) for p in I.combinations(range(n),2)]; N=len(P); idx={p:i for i,p in enumerate(P)}
    maps=set()
    for f in I.product(range(n),repeat=n):
        maps.add(tuple(idx.get(frozenset((f[min(p)],f[max(p)])),-1) for p in P))
    maps=list(maps)
    # a path ordering p0..pm (dist m..0), all other pairs never separated (dist inf) or 0; WLOG use inf except allow 0 too
    out=0
    for m in range(N-1,0,-1):
        for path in I.permutations(range(N),m+1):
            rest=[i for i in range(N) if i not in path]
            for z in I.product((0,99),repeat=len(rest)):
                d=[0]*N
                for j,i in enumerate(path): d[i]=m-j
                for i,v in zip(rest,z): d[i]=v
                if all(any(g[path[j]]==path[j+1] and all(g[r]<0 or d[g[r]]>=d[r]-1 for r in range(N) if d[r]<99)
                   and all(g[r]<0 or d[g[r]]==99 for r in range(N) if d[r]==99) for g in maps) for j in range(m)):
                    return m,[tuple(P[i]) for i in path],z
    return 0
for n in (2,3,4): print('multi',n,best(n),flush=True)
