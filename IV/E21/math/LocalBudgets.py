"""Independent finite checks for local budgets, critical sets and minimality.

A column is a nonempty antichain of nonempty subsets. Its supersets are the
failing records for one hypothesis. Every such column can arise from a fit
problem. Use subsets as parameters and permit exactly the fitting supersets
of each round. Empty failure is excluded here. Two ordered hypotheses.
"""
from collections import Counter
from itertools import product
from functools import reduce
from operator import and_


def subsets(a,b):
    return (a & b)==a


def family(n):
    full=(1<<n)-1
    def grow(row,rest):
        if row:
            yield row
        for i,x in enumerate(rest):
            yield from grow(row+(x,), [y for y in rest[i+1:] if not subsets(x,y)])
    for generators in grow((), list(range(1,full+1))):
        failed=[s for s in range(full+1) if any(subsets(g,s) for g in generators)]
        critical=sum(1<<i for i in range(n) if (full^(1<<i)) not in failed)
        assert critical==reduce(and_,generators)
        global_budget=max(g.bit_count() for g in generators)
        for h in range(min(g.bit_count() for g in generators),n+1):
            small=[s for s in failed if s.bit_count()<=h]
            yield critical,h,small,h>=global_budget,failed


def census(n):
    full=(1<<n)-1
    count=Counter()
    fs=list(family(n))
    for (a,h,F,f,fa),(b,k,G,g,fb) in product(fs,repeat=2):
        count['all']+=1
        minimal=all((full^(1<<i)) not in fa or (full^(1<<i)) not in fb for i in range(n))
        assert minimal==((a|b)==full)
        every=all((x|y)==full for x,y in product(F,G))
        if h+k==n:
            def gens(bad,cap):
                return [u for u in bad if u.bit_count()==cap and all(subsets(u,t) for t in bad)]
            # Each family is upward closed. A failing subset included in every
            # failing subset generates the entire family, by upward closure.
            principal=any(x|y==full for x,y in product(gens(fa,h),gens(fb,k)))
            assert principal==minimal
            count['sum equality']+=1
        if f and g:
            assert every==minimal
            count['global']+=1
        if every and not minimal:
            assert not (f and g)
            count['unsupported converse']+=1
        if not minimal:continue
        count['minimal']+=1
        assert every
        slack=h+k-n
        unused=h-a.bit_count()+k-b.bit_count()
        excess=(a&b).bit_count()
        assert slack==unused+excess
        ambiguous=int(len(F)>1)+int(len(G)>1)
        assert ambiguous+excess<=slack
        if not slack:
            count['extremal']+=1
            assert F==[a] and G==[b] and not (a&b)
            assert f and g
            for t in range(full+1):
                assert (t in fa)==subsets(a,t)
                assert (t in fb)==subsets(b,t)
        elif ambiguous and ambiguous+excess==slack:
            count['sharp positive slack']+=1
    print(n, len(fs), dict(count))


if __name__=='__main__':
    for n in range(1,5): census(n)

    def bad(t, gens): return any(subsets(x,t) for x in gens)
    # Rounds 0 through 4. Local budgets 2,2 on record 0123.
    # Hypothesis A fails on 01 or 234. B fails on 23.
    # The global Helly bound 2 for A fails on 234, outside 0123.
    A,B,S=[3,28],[12],15
    assert bad(S,A) and bad(S,B)
    assert all(not (bad(S^(1<<i),A) and bad(S^(1<<i),B)) for i in range(4))
    for T in range(S+1):
        assert bad(T,A)==subsets(3,T) and bad(T,B)==subsets(12,T)
    assert bad(28,A) and not any(bad(T,A) for T in range(32) if subsets(T,28) and T.bit_count()<=2)
    # A counterexample to dropping the budgets on smaller records in the converse.
    # A fails on 0 or 12. B fails on 12. Budgets 1,2 force one partition on 012,
    # yet erasing 0 leaves both failing on 12.
    A,B,S=[1,6],[6],7
    assert [t for t in range(8) if bad(t,A) and t.bit_count()<=1]==[1]
    assert [t for t in range(8) if bad(t,B) and t.bit_count()<=2]==[6]
    assert (1|6)==S and bad(6,A) and bad(6,B)
    print("outside-record example and failed converse checked")

    def profile(xs):
        failed=[]
        for mask in range(8):
            vals=[xs[i] for i in range(3) if mask>>i&1]
            if vals and max(vals)-min(vals)>2:
                failed.append(mask)
        return reduce(and_,failed),[s for s in failed if s.bit_count()<=2]
    for xs,want in [((-2,2,2),(1,0)),((-2,2,0),(0,1))]:
        a,F=profile(xs)
        b,G=profile((0,-2,2))
        assert a|b==7 and a in (1,3) and b==6
        ambiguous=int(len(F)>1)+int(len(G)>1)
        excess=(a&b).bit_count()
        assert (ambiguous,excess)==want and ambiguous+excess==4-3
        print('sharp unit-tolerance example',xs,'and (0,-2,2)',want)
