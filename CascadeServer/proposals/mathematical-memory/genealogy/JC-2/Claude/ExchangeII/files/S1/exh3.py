# n=3 exhaustive: all sets of <=2 ops (effects x reading partitions), random 3-op sets; all down-closed families of nonempty sets containing the singletons
import itertools,random,time
src=open('search.py').read().split('random.seed(1)')[0]; exec(src)
n=3; N=8
parts=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(0,1,2)]
ops=[(e,r) for e in itertools.product(range(3),repeat=3) for r in parts]
pairs=[3,5,6]; iss=[]
for k in range(4):
    for g in itertools.combinations(pairs,k): iss.append(frozenset({1,2,4,*g}))
c=0;mx=[0]*len(iss)
for i,a in enumerate(ops):
    for b in ops[i:]:
        for j,L in enumerate(run(n,[a,b],iss)):
            c+=1
            if L: mx[j]=max(mx[j],L)
print('pairs exhaustive',c,list(zip(map(sorted,iss),mx)))
random.seed(5);t=time.time();c=0
while time.time()-t<70:
    s=random.sample(ops,random.choice((3,4)))
    for j,L in enumerate(run(n,s,iss)):
        c+=1
        if L: mx[j]=max(mx[j],L)
print('3-4 ops random',c,mx)
