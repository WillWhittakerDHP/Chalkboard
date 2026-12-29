"""Check minimality by deletion, compatible pairs, and intersections.

Each column is a hypothesis. At unit tolerance a column fails on a subset
precisely when that subset contains one of its conflicting pairs. Enumerate
all 3-valued columns of lengths 3 and 4 in the two-hypothesis test.
"""
from itertools import combinations, product
from collections import Counter


def check(cols):
    S = set(range(len(cols[0])))
    bad = [[{i,j} for i,j in combinations(S,2) if abs(c[i]-c[j])>2] for c in cols]
    if not all(bad):
        return 'fits'
    # Separate baseline. Test a real interval intersection on each deletion.
    def fits(c, r):
        d = c[:r]+c[r+1:]
        return max(d)-min(d)<=2
    minimal = all(any(fits(c,r) for c in cols) for r in S)
    covers = [set.union(*ts)==S for ts in product(*bad)]
    critical = [set.intersection(*col) for col in bad]
    assert minimal == all(covers) == (set.union(*critical)==S)
    if minimal and len(S)==2*len(cols):
        assert all(len(col)==1 for col in bad)
    if minimal:
        return 'minimal'
    if any(covers):
        return 'some_only'
    return 'none_cover'


if __name__=='__main__':
    assert check(((-2,2,0,0),(0,0,-2,2)))=='minimal'
    assert check(((-2,2,2),(0,-2,2)))=='minimal'
    # Choosing 01 and 23 partitions all four, yet 02 and 23 miss round 1.
    assert check(((-2,2,2,0),(0,0,-2,2)))=='some_only'
    for n in (3,4):
        cols = list(product((-2,0,2), repeat=n))
        rows = Counter(check(c) for c in product(cols,repeat=2))
        print('rounds',n,'samples',sum(rows.values()),dict(rows))
