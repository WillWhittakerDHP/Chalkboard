# brute force: S={0..n-1}, A={0..k-1}, one act w and its iterates. R[s]=nonempty bitmask of acceptable answers
from itertools import product,combinations
def parts(n):
    def go(i,p):
        if i==n: yield tuple(p);return
        for c in range(max(p,default=-1)+2): yield from go(i+1,p+[c])
    return list(go(0,[]))
def refines(p,q): return all(q[i]==q[j] for i in range(len(p)) for j in range(i) if p[i]==p[j])
def orbit(w):
    n=len(w);f=tuple(range(n));o=[]
    while f not in o: o.append(f);f=tuple(w[x] for x in f)
    return o
def run(n,k):
    P=parts(n);RF={(p,q):refines(p,q) for p in P for q in P}
    subs=[[x for x in range(n) if m>>x&1] for m in range(1<<n)]
    orbs={w:orbit(w) for w in product(range(n),repeat=n)}
    cnt={};ex={}
    def top(L):
        return next((q for q in L if all(RF[p,q] for p in L)),None)
    for R in product(range(1,1<<k),repeat=n):
        def good(K,o):
            for f in o:
                m=(1<<k)-1
                for s in K: m&=R[f[s]]
                if not m: return False
            return True
        def table(o): return [good(K,o) for K in subs]
        def suff(p,g):
            return all(g[sum(1<<i for i in range(n) if p[i]==c)] for c in set(p))
        for w,o in orbs.items():
            g0=table(o[:1]);g=table(o)
            L0=[p for p in P if suff(p,g0)];L=[p for p in P if suff(p,g)]
            D=[p for p in L if all(p[w[i]]==p[w[j]] for i in range(n) for j in range(i) if p[i]==p[j])]
            t0,t,d=top(L0),top(L),top(D)
            if n<=3:
              # predicted criterion: pair relation transitive and classes good
              c=lambda i,j:g[(1<<i)|(1<<j)]
              cl=[sum(1<<j for j in range(n) if c(i,j)) for i in range(n)]
              pred=all(not(c(i,j) and c(j,l)) or c(i,l) for i in range(n) for j in range(n) for l in range(n)) and all(g[m] for m in cl)
              assert pred==(t is not None)
            if t is not None: assert t==d
            key=(t0 is not None,t is not None,d is not None)
            cnt[key]=cnt.get(key,0)+1;ex.setdefault(key,(R,w,t0,t,d))
    print(n,k,"(now,lasting,self-updating)");[print("  ",a,cnt[a],ex[a]) for a in sorted(cnt)]
for n,k in [(2,2),(2,3),(3,2),(3,3),(4,2)]: run(n,k)
# rotating hollow question on Z/n: coarsest self-updating observation
for n in range(2,31):
    divs=[d for d in range(2,n+1) if n%d==0] # partitions mod d, d>1 : classes proper
    ok=any(all(e%d==0 for e in divs) for d in divs)
    print(n,ok,end="; ")
