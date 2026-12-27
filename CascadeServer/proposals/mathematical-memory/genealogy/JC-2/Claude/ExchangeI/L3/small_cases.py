import itertools as I,sys
def facets(V,face):
    F=[frozenset(c) for r in range(len(V)+1) for c in I.combinations(V,r) if face(frozenset(c))]
    S=set(F); return [f for f in F if not any(f|{v} in S for v in V if v not in f)]
def retract(V,face,K):
    # f:V->K identity on K, no rainbow minimal nonface
    K0=sorted(K,key=str); V2=[v for v in V if v not in K]
    if not K: return {} if not V2 else None
    f={k:k for k in K0}
    def ok(v):
        cl={k:[u for u in f if f[u]==k] for k in K0 if k!=f[v]}
        for ch in I.product(*[[None]+cl[k] for k in cl]):
            if not face(frozenset([c for c in ch if c is not None]+[v])): return False
        return True
    def rec(i):
        if i==len(V2): return True
        for k in K0:
            f[V2[i]]=k
            if ok(V2[i]) and rec(i+1): return True
            del f[V2[i]]
        return False
    return dict(f) if rec(0) else None
def bad(V,face): return [K for K in facets(V,face) if retract(V,face,K) is None]
def exch(V,face): return all(retract(list(K)+[s],face,K) is not None for K in facets(V,face) for s in V if s not in K)
def matroid(V,face):
    F=[frozenset(c) for r in range(len(V)+1) for c in I.combinations(V,r) if face(frozenset(c))]
    return all(any(face(A|{b}) for b in B-A) for A in F for B in F if len(A)<len(B))
if __name__=="__main__":
    for m in range(1,7):
        V=['a','b','c']+list(range(m))
        N={frozenset(['a','b',i]) for i in range(m)}|{frozenset([i,i+1,'c']) for i in range(m-1)}|{frozenset(['a','c',0]),frozenset(['b','c',m-1])}
        for cap in (3,99):
            face=lambda X:len(X)<=cap and not any(n<=X for n in N)
            B=bad(V,face)
            print(m,cap,'bad',[sorted(map(str,b)) for b in B],'deletions bad:',{str(v):[sorted(map(str,b)) for b in bad([u for u in V if u!=v],face)] for v in V},flush=True)
    for n in (3,4,5):
        V=list(range(n)); subs=[frozenset(c) for r in range(2,n+1) for c in I.combinations(V,r)]
        cnt=[0]*5; ex=[]
        def gen(i,S):
            if i==len(subs):
                face=lambda X:len(X)<2 or X in S
                cnt[0]+=1; r=not bad(V,face); e=exch(V,face); mm=matroid(V,face)
                cnt[1]+=r; cnt[2]+=e; cnt[3]+=mm
                if e and not r: cnt[4]+=1; ex.append(set(S))
                assert not mm or r
                return
            gen(i+1,S)
            s=subs[i]
            if len(s)==2 or all(s-{v} in S for v in s): gen(i+1,S|{s})
        gen(0,frozenset()); print(n,'complexes,real,exch,matroid,gap',cnt)
        if ex: print([sorted(map(sorted,x)) for x in sorted(ex,key=len)[:2]])
