"""Role and multiplicity exclusions on strict-support twins. Deterministic group holdouts."""
import collections, hashlib, itertools, json, math, random, statistics, sys, time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from iv_graph import digest
import iv_candidate as d
from collections import Counter, defaultdict
start=time.monotonic()
g=d.from_edition(d.EDITION.resolve())
print(d.identity(g))
assert d.identity(g)['digest']=='b9ddcea733511232372049e5d71e6da7'
N=len(g.names)
# Kahn leaves cycles and all dependent rows unknown.
dep=list(map(len,g.out))
todo=collections.deque(i for i,x in enumerate(dep) if not x)
p={}
groups=defaultdict(list)
while todo:
    i=todo.popleft()
    c=Counter()
    for j in g.out[i]:
        c.update(p[j])
    if c:
        groups[tuple(sorted(c))].append(i)
    c[i]=1
    p[i]=c
    for k in g.into[i]:
        dep[k]-=1
        if not dep[k]:
            todo.append(k)
twins=[(k,sorted(v)) for k,v in sorted(groups.items()) if len(v)>1]
# Uniform over repeated profiles, one pair without replacement per profile.
rng=random.Random(340214)
pairs=[tuple(rng.sample(v,2)) for k,v in twins]
rng.shuffle(pairs)
print('finite',len(p),'unknown',N-len(p),'strict twin profiles',len(pairs),digest(pairs))
# Freeze a family-level evaluation split independent of response differences.
test=pairs[::5]
train=[v for j,v in enumerate(pairs) if j%5]
rows=[i for pair in pairs for i in pair]
# First-edge role then unrestricted lower continuation. Each contributing parent
# counted once, even if several roles apply. No sum across role planes.
features={}
stat={}
addr={}
for i in rows:
    c=p[i].copy()
    del c[i]
    f={(0,x,2) for x,v in c.items() if v>=2}
    f.update((0,x,4) for x,v in c.items() if v>=4)
    weights=[]
    for mask in [1,2,4]:
        q=Counter()
        for j,b in g.out[i].items():
            if b & (mask*9): q.update(p[j])
        f.update((mask,x,t) for x,v in q.items() for t in (1,2) if v>=t)
        weights.append(q.total())
    features[i]=f
    # Binary least significant digits as a 2-adic address. Conventional
    # LSB-first trie is identical by construction. Two rival genealogies.
    addr[i]=(c.total(),weights[0]+2*weights[1]+3*weights[2])
    stat[i]=(len(c),c.total(),sum(v*v for v in c.values()),max(c.values()))
print('row moments digest',digest(sorted(stat.items())), 'read+sparse s',round(time.monotonic()-start,2))
def valuation(x):
    return (x&-x).bit_length()-1 if x else 999
def occupancy(P,A):
    return [sum(valuation(A[i][k]-A[j][k])<depth for i,j in P) for k in [0,1] for depth in [1,2,4,8]]
def distinct(pair,mask):
    i,j=pair
    return any(z[0] in mask for z in features[i]^features[j])
def report(P):
    return [sum(distinct(r,mask) for r in P) for mask in [(0,),(1,),(2,),(4,),(1,2,4),(0,1,2,4)]]
print('exact union split ceilings count/stmt/def/proof/typed/all',report(train),report(test))
print('2-adic first differences, depth 1 2 4 8, mass then roles',occupancy(test,addr))
a=list(addr.values()); random.Random(724).shuffle(a)
print('permuted',occupancy(test,dict(zip(rows,a))))
# Posting hit means barred for that threshold rule. Random conjunctions /
# disjunctions drawn only from training; adaptivity re-scores the pool.
pos={u:k for k,u in enumerate(rows)}
post=defaultdict(int)
for i in rows:
    for f in features[i]:
        post[f]|=1<<pos[i]
def sample(seed):
    r=random.Random(seed)
    chosen=[]
    # One randomly sampled directional residual per contrasting training pair.
    for i,j in train:
        diff=sorted(features[i]^features[j])
        if diff: chosen.append(r.choice(diff))
    pool=sorted(set(chosen))
    controls=[('one',(f,)) for f in pool]
    for _ in range(600):
        i,j=r.choice(train)
        eligible=sorted(features[i]|features[j])
        if len(eligible)>1:
            fs=tuple(r.sample(eligible,r.randint(2,min(3,len(eligible)))))
            controls.extend([('all',fs),('any',fs)])
    def banned(rule):
        op,fs=rule
        m=post[fs[0]]
        for f in fs[1:]:
            m=m & post[f] if op=='all' else m | post[f]
        return m
    # Dedup by training response only. Do not inspect held-out bits to select.
    trainbits=sum(3<<pos[i] for i,j in train)
    unique={}
    for rule in controls:
        m=banned(rule)
        unique.setdefault(m&trainbits,m)
    masks=list(unique.values())
    r.shuffle(masks)
    train0=sum(1<<pos[i] for i,j in train)
    test0=sum(1<<pos[i] for i,j in test)
    split=lambda m:m^(m>>1)
    # Each pair occupies two adjacent bits. Score only unresolved training pairs.
    for mode in ['random','fixed','balanced','rare','entropy','typedNear']:
        un=train0
        unseen=test0
        keep=[]
        near=sum(1<<pos[i] for i,j in train if (addr[i][0]-addr[j][0])%8==0 and (addr[i][1]-addr[j][1])%8!=0)
        available=masks.copy()
        while len(keep)<16 and available and un:
            def score(m):
                rem=train0 if mode=='fixed' else un
                gain=(rem&split(m)).bit_count()
                hits=(m&(rem|(rem<<1))).bit_count()
                small=min(hits,2*rem.bit_count()-hits)
                if mode=='entropy':
                    # Binary entropy on the rows of still unresolved training pairs.
                    return small,gain
                if mode=='typedNear':
                    return (rem&near&split(m)).bit_count(),gain
                if mode=='rare': return gain/(1+small),gain
                return gain,small
            m=available[0] if mode=='random' else max(available,key=score)
            available.remove(m)
            keep.append(m)
            un &= ~split(m)
            unseen &= ~split(m)
        # Restore by removing one rule and recomputing the union, no lossy subtraction.
        total=0
        for m in keep: total |= m
        rest=0
        for m in keep[1:]: rest |= m
        assert rest|keep[0]==total
        print(seed,mode,len(masks),'train/test split',len(train)-un.bit_count(),len(test)-unseen.bit_count(),'withdraw release', (total^rest).bit_count())
for s in (34,735):
    sample(s)
# Closest equal-mass address pairs which disagree across typed first-edge
# planes. Choose and freeze by opaque IDs before name recovery.
cases=[]
for i,j in test:
    if addr[i][0]!=addr[j][0] or not features[i]^features[j]:continue
    gap=len(features[i]^features[j])
    cases.append((gap,i,j))
print('equal mass distinct',len(cases),'frozen',digest(sorted(cases)))
for gap,i,j in sorted(cases)[:3]:
    mask,x,threshold=min(features[i]^features[j])
    print('reveal',i,j,gap,stat[i],stat[j],g.names[i],g.names[j],mask,g.names[x],threshold)
# Independent path recurrence from the selected direct parents at the reveal.
adj=g.view(keep=p.__contains__)
for gap,i,j in sorted(cases)[:2]:
    role,x,threshold=min(features[i]^features[j])
    for v in [i,j]:
        count=0
        for u,b in g.out[v].items():
            if not role or b&(role*9):
                count += d.count_routes(adj,[u],[x]) if u!=x else 1
        print('selected',v,x,role,threshold,count)
        assert (count>=threshold)==((role,x,threshold) in features[v])
print('elapsed',round(time.monotonic()-start,2))
