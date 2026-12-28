import itertools,random
from collections import Counter
def ker(n,a): 
    return [X for X in range(1<<n) if all(((X>>i)&1)==(a[i]&X==0) for i in range(n))]
def run(n,a,o):
    X=(1<<n)-1
    for i in o:
        if a[i]&X: X&=~(1<<i)
    return X
def crit(n,a):
    for i in range(n):
        A=a[i]|1<<i
        if not any(C&~A==0 and all((not C>>m&1) or (a[m]&~C==0 and not a[m]>>m&1) for m in range(n)) for C in range(1,1<<n)): return False
    return True
def reach(n,a,s):
    seen={s};st=[s]
    while st:
        X=st.pop()
        for i in range(n):
            Y=X&~(1<<i) if a[i]&X else X|1<<i
            if Y not in seen: seen.add(Y);st.append(Y)
    return seen
for n in range(1,5):
    cnt=Counter();bad=0;unr=0;unrall=0;ex=None;one=Counter()
    allg=itertools.product(range(1<<n),repeat=n)
    for a in allg:
        K=set(ker(n,a));outs={run(n,a,o) for o in itertools.permutations(range(n))}
        assert K<=outs
        ev=outs<=K
        if ev!=crit(n,a): bad+=1
        cnt['none' if not K else 'every' if ev else 'some', min(len(K),3)]+=1
        if K:
            for s in outs:
                r=reach(n,a,s)
                if not r&K: unr+=1; ex=a
                if not K<=r: unrall+=1; 
        # a truthful accusation opening, no path j->i
        if len(K)==1:
            k=next(iter(K))
            for i in range(n):
              for j in range(n):
                if not k>>j&1 and k>>i&1 and not a[i]>>j&1:
                    b=list(a);b[i]|=1<<j
                    one[len(ker(n,b))]+=1
    print(n,dict(cnt),'critbad',bad,'unreach',unr,ex,'notall',unrall,'after truth',dict(one))
