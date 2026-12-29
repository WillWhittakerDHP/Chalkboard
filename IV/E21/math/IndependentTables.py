"""Enumerate monotone truth tables directly, independently of antichain generation."""
from collections import Counter
from itertools import product
from functools import reduce
from operator import and_
def census(n,k):
    R=(1<<n)-1
    rec=range(R+1)
    bits=[1<<r for r in range(n)]
    erases=[R^b for b in bits]
    children={t:[t^b for b in bits if t&b] for t in rec}
    # Fail on full, fit empty. Upward closure via immediate extensions.
    cols=[]
    for table in range(1<<R,1<<(R+1),2):
        bad={t for t in rec if table>>t&1}
        if any(u in bad for t in rec if t not in bad for u in children[t]):continue
        K=sum(b for b in bits if R^b not in bad)
        assert K==reduce(and_,bad)
        for h in range(1,n+1):
            small={t for t in bad if t.bit_count()<=h}
            if not small:continue
            L=reduce(and_,small)
            glob=all(any(u&t==u for u in small) for t in bad)
            principal=any(u.bit_count()==h and all((u&t==u)==(t in bad) for t in rec) for u in small)
            assert K&L==K
            assert h>=K.bit_count()+(len(small)>1)
            if h==K.bit_count():assert principal and small=={K} and glob
            cols.append((bad,h,K,L,glob,principal,len(small)>1))
    stats=Counter()
    for cs in product(cols,repeat=k):
        stats["all"]+=1
        faildel=[d for d in erases if all(d in c[0] for c in cs)]
        minimal=not faildel
        size=sum(c[1] for c in cs)
        deg=[sum(bool(c[2]&b) for c in cs) for b in bits]
        assert minimal==all(deg)
        # All choices cover iff every round belongs to some column's mandatory intersection.
        cover=all(any(c[3]&b for c in cs) for b in bits)
        global_bound=all(c[4] for c in cs)
        # Only simultaneous failing deletions need witnesses.
        deletion_bound=all(all(c[3]&~d==0 for c in cs) for d in faildel)
        if deletion_bound:assert cover==minimal
        if global_bound:assert deletion_bound
        stats['global']+=global_bound
        stats['false_converse']+=cover and not minimal
        stats['false_at_equality']+=cover and not minimal and size==n
        if size==n:
            stats['equality']+=1
            assert minimal==(all(c[5] for c in cs) and all(deg))
        if not minimal:continue
        stats['minimal']+=1
        assert cover
        unused=sum(c[1]-c[2].bit_count() for c in cs)
        excess=sum(d-1 for d in deg)
        assert unused+excess==size-n
        assert sum(c[6] for c in cs)+sum(d>1 for d in deg)<=size-n
        if size==n:
            stats['extremal']+=1
            assert all(d==1 for d in deg) and global_bound
    print('n',n,'P',k,'columns',len(cols),dict(stats))
    return stats
total=sum([census(n,2) for n in range(1,5)],Counter())
print('pair total',dict(total))
assert [total[k] for k in ['all','minimal','equality','extremal','false_converse']]==[287231,2132,40339,22,550]
census(3,3)
# Empty parameter type forces every record to fail for every p, hence MinFail iff S is empty.
# Empty hypothesis space also makes every record fail. Check both and zero-budget saturation.
for n,k in product(range(5),repeat=2):
    for h in product(range(3),repeat=k):
        assert (n==0 and sum(h)==n)==(n==0 and all(a==0 for a in h))
        if n==0:assert sum(h)==sum(a-0 for a in h)
print("empty-record arithmetic checked")
