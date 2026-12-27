# lower F2-homology of unions of r-part partition families (= pure realizable families of rank r)
import itertools as I,random
from collections import Counter
def rank(rows):
    piv={}
    for r in rows:
        while r:
            h=r.bit_length()-1
            if h in piv: r^=piv[h]
            else: piv[h]=r; break
    return len(piv)
def betti(fac,n,r):
    F=[set() for _ in range(r+1)]
    for t in fac:
        for k in range(r+1):
            F[k]|=set(I.combinations(t,k))
    idx=[{s:i for i,s in enumerate(sorted(f))} for f in F]
    rk=[0]*(r+2)
    for k in range(1,r+1):
        rk[k]=rank([sum(1<<idx[k-1][s[:i]+s[i+1:]] for i in range(k)) for s in F[k]])
    return [len(F[k])-rk[k]-rk[k+1] for k in range(r+1)]  # reduced, index k = dim k-1
def trans(f,r): return {t for t in I.combinations(range(len(f)),r) if len({f[v] for v in t})==r}
random.seed(1)
M5=[(0,1,2),(0,1,3),(0,2,4),(1,3,4),(2,3,4)]; print('gap complex betti',betti(M5,5,3))
# all pairs of partitions, n<=6
for n,r in((5,3),(6,3),(6,4),(7,3)):
    parts=[f for f in I.product(range(r),repeat=n) if len(set(f))==r and all(f[i]<=max(f[:i],default=-1)+1 for i in range(n))]
    T=[trans(f,r) for f in parts]; c=Counter()
    for a,b in I.combinations(range(len(T)),2):
        c[tuple(betti(T[a]|T[b],n,r)[:-1])]+=1
        if sum(c.values())>=15000: break
    print('pairs',n,r,dict(c))
c=Counter()
for _ in range(6000):
    r=random.choice([3,4]); n=random.randint(r+2,9); k=random.randint(2,5); S=set()
    for _ in range(k):
        f=list(range(r))+[random.randrange(r) for _ in range(n-r)]; random.shuffle(f); S|=trans(f,r)
    b=betti(S,n,r); c[(r,)+tuple(b[:-1])]+=1
print('random unions',dict(c))
