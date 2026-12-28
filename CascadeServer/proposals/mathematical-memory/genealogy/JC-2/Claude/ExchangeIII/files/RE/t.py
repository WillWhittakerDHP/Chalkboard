import random,itertools
# exact machines, states 0..n-1; goal I: random persistent k-local goal = no bad k-set, badness closed backwards
def subs(G,k): 
    G=sorted(G); return [frozenset(c) for r in range(1,k+1) for c in itertools.combinations(G,r)]
def post(m,e,o,G): return frozenset(m[e][x][1] for x in G if m[e][x][0]==o)
stat={}
for it in range(3000):
    n=random.randint(3,5);k=random.choice([1,2,3]);q=random.choice([1,2,3]);O=2
    m=[[(random.randrange(O) if random.random()<.4 else 0,random.randrange(n)) for _ in range(n)] for _ in range(q)]
    A=[frozenset(c) for r in range(0,n+1) for c in itertools.combinations(range(n),r)]
    bad=set(random.sample(subs(range(n),k),random.randint(1,3)))
    I={G for G in A if not any(b<=G for b in bad)}
    ch=True
    while ch: # make persistent by shrinking, keeping k-locality via bad sets
        ch=False
        for b in subs(range(n),k):
            if b in I and any(post(m,e,o,b) not in I for e in range(q) for o in range(O)):
                bad.add(b); ch=True; I={G for G in A if not any(b<=G for b in bad)}
    W=set(I);ch=True
    while ch:
        ch=False
        for G in A:
            if G not in W and any(all(post(m,e,o,G) in W for o in range(O)) for e in range(q)): W.add(G);ch=True
    def reach(G):
        S={G};st=[G]
        while st:
            H=st.pop()
            for e in range(q):
                for o in range(O):
                    K=post(m,e,o,H)
                    if K not in S:S.add(K);st.append(K)
        return S
    NL={G for G in A if reach(G)<=W}
    for G in A:
        loc=all(P in NL for P in subs(G,k)); assert loc==(G in NL)
        wl=all(P in W for P in subs(G,k)); key=(G in I,G in NL,wl==(G in W)); stat[key]=stat.get(key,0)+1
print("never-lost is k-local in all; (in I, never lost, Win k-local):",stat)
