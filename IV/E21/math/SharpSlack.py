"""A family attaining every split of the excess in the critical incidence bound."""
from itertools import product,combinations

def columns(a,b,c):
    # Per block two nonzero columns local to the block. Extra blocks have no slack.
    n=3*(a+b)+2*c
    def embed(start,ys):
        return (0,)*start+ys+(0,)*(n-start-len(ys))
    for i in range(a+b):
        yield embed(3*i,(-2,2,2) if i<a else (-2,2,0))
        yield embed(3*i,(0,-2,2))
    for j in range(c):yield embed(3*(a+b)+j*2,(-2,2))

def verify(cols):
    n=len(cols[0])
    owners=[0]*n
    ambiguous=0
    unused=0
    for xs in cols:
        # Closed intervals of radius one, with integer centres. Exact arithmetic.
        failures=[{i,j} for i,j in combinations(range(n),2) if abs(xs[i]-xs[j])>2]
        assert failures
        crit=set.intersection(*failures)
        direct=set()
        for i in range(n):
            left=xs[:i]+xs[i+1:]
            if max(left)-min(left)<=2:direct.add(i)
        assert crit==direct
        for i in crit:owners[i]+=1
        ambiguous+=int(len(failures)>1)
        unused+=2-len(crit)
    assert min(owners)>=1
    excess=sum(d-1 for d in owners)
    assert unused+excess==2*len(cols)-n
    return (ambiguous,excess,sum(d>1 for d in owners),unused)
for a,b,c in product(range(7),repeat=3):
    if not a+b+c: continue
    assert verify(list(columns(a,b,c)))==(a,b,b,a)
for d in range(2,17):
    star=[(-2,)+tuple(2 if i==j else 0 for i in range(d)) for j in range(d)]
    assert verify(star)==(0,d-1,1,0)
print('342 block families attain the ambiguity plus overlap bound. 15 stars separate degree excess from overlap count.')
