# n=5 facts: gap complexes up to isomorphism, and whether the links of realizable families are realizable
import itertools as I
from small_cases import *
V=list(range(5)); subs=[frozenset(c) for r in range(2,6) for c in I.combinations(V,r)]
P=list(I.permutations(V)); gap=set(); real=[]
def canon(S): return min(tuple(sorted(tuple(sorted(p[v] for v in s)) for s in S)) for p in P)
def gen(i,S):
    if i==len(subs):
        face=lambda X:len(X)<2 or X in S
        if exch(V,face):
            if bad(V,face): gap.add(canon(S))
            else: real.append(S)
        return
    gen(i+1,S); s=subs[i]
    if len(s)==2 or all(s-{v} in S for v in s): gen(i+1,S|{s})
gen(0,frozenset())
print('gap classes',len(gap)); [print(len(g),g) for g in gap]
R=set(canon(S) for S in real); print('realizable classes',len(R))
def euler(S): return sum((-1)**(len(s)-1) for s in S)+5-1
print('reduced Euler chars by dim',sorted({(max(map(len,S),default=1),euler(S)) for S in R}))
