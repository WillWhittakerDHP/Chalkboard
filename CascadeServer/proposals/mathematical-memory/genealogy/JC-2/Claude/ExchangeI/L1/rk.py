from itertools import product
def rank(k):
    P=list(product(range(3),repeat=k)); n=len(P)
    cov=[sum(1<<j for j,s in enumerate(P) if all(a!=b for a,b in zip(c,s))) for c in P]
    full=(1<<n)-1
    by=[[c for c in cov if c>>j&1] for j in range(n)]
    m=2**k
    def go(u,t):
        if u==0:return True
        if t*m<bin(u).count('1'):return False
        j=(u&-u).bit_length()-1
        return any(go(u&~c,t-1) for c in by[j])
    t=1
    while not go(full,t):t+=1
    return t
for k in range(1,5):print(k,rank(k),1.5**k,flush=True)
