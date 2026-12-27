# systems: ops = (eff tuple, read tuple). masks for sets. compares strategies, lists, and the theoretical bound
import itertools,random,sys,time
def run(n,ops,issues):
    N=1<<n
    def step(e,S):
        eff,rd=ops[e]; d={}
        for x in range(n):
            if S>>x&1: d[rd[x]]=d.get(rd[x],0)|1<<eff[x]
        return tuple(d.values())
    st=[[step(e,S) for S in range(N)] for e in range(len(ops))]
    im=[[0]*N for _ in ops]
    for e,(eff,_) in enumerate(ops):
        for S in range(N):
            m=0
            for x in range(n):
                if S>>x&1:m|=1<<eff[x]
            im[e][S]=m
    # BFS over configurations (sets of cells)
    start=frozenset([N-1]); dist={start:0}; order=[start]
    for c in order:
        for e in range(len(ops)):
            d=frozenset(t for S in c for t in st[e][S])
            if d not in dist: dist[d]=dist[c]+1; order.append(d)
    out=[]
    for I in issues:
        J=set(I); ch=True
        while ch:
            ch=False
            for S in list(J):
                if any(im[e][S] not in J for e in range(len(ops))): J.discard(S); ch=True
        W=set(J); ch=True
        while ch:
            ch=False
            for S in range(1,N):
                if S not in W and any(all(t in W for t in st[e][S]) for e in range(len(ops))): W.add(S); ch=True
        win=(N-1) in W
        L=next((dist[c] for c in order if all(S in J for S in c)),None)
        assert win==(L is not None)
        out.append(L)
    return out
def rand_issue(n,overlap):
    N=1<<n
    if not overlap:
        f=[random.randrange(n) for _ in range(n)]
        gens=[sum(1<<x for x in range(n) if f[x]==a) for a in range(n)]
    else:
        gens=[1<<x for x in range(n)]+[random.randrange(1,N) for _ in range(random.randrange(2,2+2*n))]
    return frozenset(S for S in range(1,N) if any(S&~g==0 for g in gens))
random.seed(1)
for n in (3,4,5,6):
    best={0:(0,),1:(0,)}; T=time.time(); cnt=0; won=0
    while time.time()-T<25:
        k=random.choice((2,2,3)); ops=[]
        for _ in range(k):
            r=random.random()
            if r<.35: p=list(range(n)); random.shuffle(p)
            elif r<.75:
                p=list(range(n)); 
                if random.random()<.5: p=p[1:]+p[:1]
                p[random.randrange(n)]=random.randrange(n)
            else: p=[random.randrange(n) for _ in range(n)]
            rd=[0]*n
            if random.random()<.5: rd[random.randrange(n)]=1
            ops.append((tuple(p),tuple(rd)))
        iss=[rand_issue(n,0) for _ in range(3)]+[rand_issue(n,1) for _ in range(6)]
        for i,L in enumerate(run(n,ops,iss)):
            cnt+=1
            if L is not None:
                won+=1; o=int(i>=3)
                if L>best[o][0]: best[o]=(L,ops,sorted(iss[i]))
    print(n,'instances',cnt,'winnable',won,'max len single',best[0][0],'overlap',best[1][0],'(n-1)^2',(n-1)**2,'bound',n*(n*n-1)//2,flush=True)
    print('   ',best[1][1:],flush=True)
