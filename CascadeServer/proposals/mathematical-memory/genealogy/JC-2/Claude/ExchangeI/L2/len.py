# longest shortest master word over reduced lossless systems: n states, k tests, 2 reports
import itertools,random,sys
def cls(n,ts):
    c=[0]*n
    while True:
        k=[tuple([c[s]]+[(r[s],c[x[s]]) for r,x in ts]) for s in range(n)]
        ids={v:i for i,v in enumerate(sorted(set(k)))}
        d=[ids[v] for v in k]
        if len(set(d))==len(set(c)): return d
        c=d
def ok(n,ts):
    if len(set(cls(n,ts)))<n: return False
    return all(len({(r[s],x[s]) for s in range(n)})==n for r,x in ts)
def shortest(n,ts):
    st=frozenset([frozenset(range(n))]);seen={st};fr=[st];d=0
    while fr:
        nf=[]
        for p in fr:
            if not p: return d
            for r,x in ts:
                q=set()
                for b in p:
                    for v in (0,1):
                        c=frozenset(x[s] for s in b if r[s]==v)
                        if len(c)>1:q.add(c)
                q=frozenset(q)
                if q not in seen: seen.add(q);nf.append(q)
        fr=nf;d+=1
def tests(n):
    return [(r,x) for r in itertools.product((0,1),repeat=n) for x in itertools.product(range(n),repeat=n) if len(set(zip(r,x)))==n]
random.seed(1)
for n in (2,3,4,5,6):
  for k in (1,2,3):
    if n<=4:
        T=tests(n);N=len(T)**k
        exact=N<=300000
        it=itertools.product(T,repeat=k) if exact else ([random.choice(T) for _ in range(k)] for _ in range(60000))
    else:
        exact=False
        def g():
            while True:
                r=[random.random()<(1/n if random.random()<.5 else .5) for _ in range(n)];r=[int(v) for v in r]
                if random.random()<.6:
                    r=[0]*n
                    if random.random()<.5:r[random.randrange(n)]=1
                x=list(range(n));random.shuffle(x)
                if random.random()<.4:
                    x=[random.randrange(n) for _ in range(n)]
                if len(set(zip(r,x)))==n:return r,x
        it=([g() for _ in range(k)] for _ in range(60000))
    best=0;c=0
    for ts in it:
        if ok(n,ts):
            c+=1;b=shortest(n,ts);best=max(best,b)
    print(n,k,'exhaustive' if exact else 'sampled',c,'max',best,flush=True)
