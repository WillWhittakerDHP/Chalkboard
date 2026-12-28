import sys;sys.argv=['x']
src=open('c.py').read().split('for n in range(1,5)')[0];exec(src)
def oddcyc(n,a):
    # odd simple directed cycle
    for L in range(1,n+1,2):
        for c in itertools.permutations(range(n),L):
            if all(a[c[k]]>>c[(k+1)%L]&1 for k in range(L)): return True
    return False
def trapped(n,a,K):
    return any(not reach(n,a,s)&K for s in range(1<<n))
for n in (2,3,4):
    c=Counter();ex={}
    for a in itertools.product(range(1<<n),repeat=n):
        K=set(ker(n,a)); irr=not any(a[i]>>i&1 for i in range(n)); o=oddcyc(n,a)
        if K:
            t=trapped(n,a,K); k=(irr,'odd' if o else 'noodd',t); c[k]+=1; ex.setdefault(k,a)
        else: assert o
    print(n,dict(c),{k:v for k,v in ex.items() if k[2]})
random.seed(1);t=0;m=0
while m<20000:
    n=random.choice((5,6)); a=[sum((random.random()<.25)<<j for j in range(n) if j!=i) for i in range(n)]
    if oddcyc(n,a): continue
    m+=1; K=set(ker(n,a)); assert K; t+=trapped(n,a,K)
print('n5,6 no odd cycle',m,'trapped',t)
