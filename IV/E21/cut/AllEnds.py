"""Bounded independent oracle on all four-vertex digraphs and disjoint nonempty ends."""
from pathlib import Path
import hashlib, signal, resource, runpy, sys, itertools, collections, random
resource.setrlimit(resource.RLIMIT_AS,(256<<20,256<<20))
signal.alarm(5)
tests=runpy.run_path(str(Path(__file__).with_name('CutCertificates.py')))
src=Path(sys.argv[1]).read_bytes()
sha='8ea60630b2e89529974ccc8f5bb518ee3456607646b467a6c29d0a7b58409bc4'
if not __debug__ or hashlib.sha256(src).hexdigest()!=sha:
    raise SystemExit('requires exact corrected source, with assertions enabled')
solve=tests['load'](src)['smallest_cut']
verify=tests['verify']
results=collections.Counter()
def check(adj,s,t,k):
    ans=solve(adj,s,t,k)
    try:
        results[verify(adj,s,t,k,ans)]+=1
    except AssertionError:
        print(adj,s,t,k,ans)
        raise
def group(x):
    return [[i for i,c in enumerate(x) if c==j] for j in (1,2,3)]
if sys.argv[2]=='sample':
    r=random.Random(592)
    for _ in range(10000):
        n=r.randint(5,10)
        chance=r.uniform(0.06,0.48)
        adj=[[j for j in range(n) if i!=j and r.random()<chance] for i in range(n)]
        x=[1,2]+r.choices([0,1,2,3],weights=[7,1,1,2],k=n-2)
        r.shuffle(x)
        check(adj,*group(x))
elif sys.argv[2]=='diamond':
    for n in (2,3,4,6):
        for order in itertools.permutations(range(1,n+1)):
            adj=[list(order)]+[[n+1] for _ in order]+[[]]
            for k in [[],*[[i] for i in order],list(order)]:
                check(adj,[0],[n+1],k)
                c,paths=solve(adj,[0],[n+1],k)
                if len(k)==1: assert paths==[[0,k[0],n+1]]
                if n==2: print(order,k,c,paths)
else:
    block=int(sys.argv[2])
    assert 0<=block<16
    ends=[group(x) for x in itertools.product(range(4),repeat=4) if 1 in x and 2 in x]
    assert len(ends)==110
    for mask in range(block*256,(block+1)*256):
        adj=[[] for i in range(4)]
        for bit,(i,j) in enumerate(itertools.permutations(range(4),2)):
            if mask>>bit&1: adj[i].append(j)
        for args in ends: check(adj,*args)
print(sys.argv[2],sum(results.values()),*(results[key] for key in ('separated','protected','unique','tied')))
