from itertools import product,combinations
def parts(xs):
    if not xs: yield []; return
    x,r=xs[0],xs[1:]
    for p in parts(r):
        yield [[x]]+p
        for i in range(len(p)): yield p[:i]+[[x]+p[i]]+p[i+1:]
T=[frozenset(),frozenset([0]),frozenset([1]),frozenset([0,1])]
sw=lambda t:frozenset(1-x for x in t)
def study(H,gh,gy,Y,A):
    ok=[]
    for p in parts(H):
        cl={h:frozenset(c) for c in p for h in c}
        if any(frozenset(gh(x) for x in c)not in set(map(frozenset,p)) for c in p): continue
        def test(h,t):
            for y in Y:
                if all(y in A(k,t) for k in cl[h]) and (not(gh(h) in cl[h] and sw(t)==t) or gy(y)==y): return True
            return False
        if all(test(h,t) for h in H for t in T): ok.append(p)
    mx=[p for p in ok if not any(q!=p and len(q)<len(p) and all(any(set(c)<=set(d) for d in q) for c in p) for q in ok)]
    return len(ok),mx
H=[(0,),(1,),(0,1),(1,0)]
gh=lambda h:tuple(1-x for x in h)
gy=lambda y:y if y is None else 1-y
print("name any:",study(H,gh,gy,[0,1],lambda h,t:[0,1]))
cite=lambda h,t:[s for s in h if s not in t] or [None]
print("cite standing:",study(H+[()],gh,gy,[0,1,None],cite))
# linked example: history (kind, first); claims 0,1
def A(h,l):
    k,b=h
    says=lambda s:[0,1] if k==0 else ([1] if s==b else [0])
    r=[c for c in (0,1) if any(c in says(s) for s in (0,1) if s not in l)]
    return r or [None]
L=[(),(0,),(1,),(0,1),(1,0)]
n=0;stage=0
for f in product([0,1,None],repeat=5):
  F=dict(zip(L,f)); b=0
  if all(F[l] in A((k,b),l) for k in(0,1) for l in L):
    stage+=1
    if all(F[l+(x,)]==F[l] for k in (0,1) for l in L for x in (0,1) if l+(x,) in L and F[l] in A((k,b),l+(x,))): n+=1
print("right per stage",stage,"keeping",n)
