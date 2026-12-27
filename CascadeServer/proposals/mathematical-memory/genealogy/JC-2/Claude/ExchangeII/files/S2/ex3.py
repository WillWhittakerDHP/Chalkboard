# n=3, two operations, all systems and all questions (families of groups): largest shortest list
import itertools
n=3;N=8;maps=list(itertools.product(range(n),repeat=n));reads=[(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
def im(t,a): return sum({1<<t[x] for x in range(n) if a>>x&1})
I={t:[im(t,a) for a in range(N)] for t in maps}
fam=[]
for bits in range(16):
    f={0,1,2,4}|{s for i,s in enumerate((3,5,6)) if bits>>i&1}
    if bits>>3: 
        if len(f)<7: continue
        f.add(7)
    fam.append(f)
ops=[(t,r) for t in maps for r in reads]; best={}
for o in itertools.combinations_with_replacement(ops,2):
    for f in fam:
        L=set(f)
        while 1:
            M={a for a in L if all(I[t][a] in L for t,_ in o)}
            if M==L: break
            L=M
        if 7 in L: continue
        cur={frozenset([7])};seen=set(cur);d=0;ans=None
        while cur and ans is None:
            d+=1;nx=set()
            for c in cur:
                for t,r in o:
                    k=frozenset(z for a in c for b in(0,1) for z in[I[t][sum(1<<x for x in range(n) if a>>x&1 and r[x]==b)]] if z not in L)
                    if not k: ans=d
                    if k not in seen: seen.add(k);nx.add(k)
            cur=nx
        if ans: 
            key=(len(f)); best[key]=max(best.get(key,0),ans)
print("n=3 exhaustive, 2 ops; max list by number of groups allowed:",best)
