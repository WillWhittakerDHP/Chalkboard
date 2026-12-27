# Is "a strategy settles" the same as "some list settles"?  effects functions of the situation, readings noisy.
import random,itertools,sys
def trial(rng,n,ne,no,total,func=True):
    full=(1<<n)-1
    acts=[]
    for _ in range(ne):
        a=[]
        for x in range(n):
            rs=[o for o in range(no) if rng.random()<.5]
            if total and not rs: rs=[rng.randrange(no)]
            ef=rng.randrange(n)
            a.append([(o,ef if func else rng.randrange(n)) for o in rs])
        acts.append(a)
    P=range(1<<n)
    def posts(e,U):
        r=[0]*no
        for x in range(n):
            if U>>x&1:
                for o,y in acts[e][x]: r[o]|=1<<y
        return r
    op=[[all(acts[e][x] for x in range(n) if U>>x&1) for U in P] for e in range(ne)]
    po=[[posts(e,U) for U in P] for e in range(ne)]
    # random issue: down-closed, then largest preserved part
    gens=[rng.randrange(1<<n) for _ in range(rng.randint(1,3))]
    I={U for U in P if any(U&~g==0 for g in gens)}|{0}
    while True:
        J={U for U in I if all(p in I for e in range(ne) for p in po[e][U])}
        if J==I: break
        I=J
    W=set(I)
    while True:
        N={U for U in P if U in W or any(op[e][U] and all(p in W for p in po[e][U]) for e in range(ne))}
        if N==W: break
        W=N
    if full not in W or full in I: return None
    start=frozenset([full]);seen={start};todo=[start]
    while todo:
        F=todo.pop()
        if all(U in I for U in F): return True
        for e in range(ne):
            if all(op[e][U] for U in F):
                G=frozenset(p for U in F for p in po[e][U])
                if G not in seen: seen.add(G);todo.append(G)
    return (acts,sorted(I))
rng=random.Random(1)
for total,func in((1,1),(0,1),(1,0)):
    c=[0,0];bad=None
    for _ in range(60000):
        r=trial(rng,rng.choice([3,4]),2 if rng.random()<.5 else 3,2,total,func)
        if r is None: continue
        if r is True:c[0]+=1
        else:
            c[1]+=1;bad=bad or r
    print("total" if total else "blocking","function" if func else "noisy effect","lists suffice",c[0],"fail",c[1],bad)
