# world on n states, acts as tuples; is identity of the origin settleable by one adaptive run?
import itertools as I
def reduced(n,acts,m):
    c=list(m)
    while 1:
        k=[(c[s],)+tuple(c[a[s]] for a in acts) for s in range(n)]
        if len(set(k))==len(set(c)): return len(set(c))==n
        ix={v:i for i,v in enumerate(sorted(set(k)))}; c=[ix[v] for v in k]
def ok(n,acts,m):
    def split(P): return [Q for Q in (frozenset(x for x in P if m[x]==b) for b in (0,1)) if len(Q)>1]
    start=split(range(n)); seen={};todo=list(start)
    while todo:
        P=todo.pop()
        if P in seen: continue
        seen[P]=[]
        for a in acts:
            im=frozenset(a[x] for x in P)
            if len(im)==len(P):
                q=split(im); seen[P].append(q); todo+=q
    good=set();ch=True
    while ch:
        ch=False
        for P in seen:
            if P not in good and any(all(q in good for q in o) for o in seen[P]): good.add(P);ch=True
    return all(P in good for P in start)
def run(n,k,name,af,cf):
    maps=[f for f in I.product(range(n),repeat=n) if af(f)]
    tot=bad=0;ex=None
    for acts in I.combinations(maps,k):
        if not all(cf(f,g) for f,g in I.combinations(acts,2)): continue
        for m in I.product((0,1),repeat=n):
            if reduced(n,acts,m):
                tot+=1
                if not ok(n,acts,m): bad+=1; ex=ex or (acts,m)
    print(name,"n",n,"acts",k,"reduced",tot,"unsettleable",bad,ex,flush=True)
T=lambda *a:True
com=lambda f,g:all(f[g[x]]==g[f[x]] for x in range(len(f)))
idem=lambda f:all(f[f[x]]==f[x] for x in range(len(f)))
inj=lambda f:len(set(f))==len(f)
oneinj=lambda f,g:inj(f) or inj(g)
for n in (2,3): run(n,2,"all",T,T)
run(3,3,"all",T,T)
for n in (3,4): run(n,1,"single",T,T); run(n,2,"injective",inj,T)
run(4,2,"all",T,T); run(4,2,"commuting",T,com)
run(4,2,"one of two injective",T,oneinj)
run(4,2,"idempotent",idem,T)
for n in (4,5): 
  for k in (2,3): run(n,k,"commuting idempotent",idem,com)
run(6,2,"commuting idempotent",idem,com)
