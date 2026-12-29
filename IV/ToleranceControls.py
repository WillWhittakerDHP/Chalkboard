"""An exact finite control for UniqueFailure. Run with Python 3."""
from itertools import combinations

def bad_pairs(columns):
    # Intervals of radius one meet iff the largest centre difference is <= 2.
    ids = range(len(columns[0]))
    return [{(a,b) for a,b in combinations(ids,2) if abs(col[a]-col[b])>2}
            for col in columns]

def examine(label, columns):
    pairs=bad_pairs(columns)
    full=all(pairs)
    n=len(columns[0])
    minimal=full and all(any(all(i in pair for pair in bad) for bad in pairs)
                         for i in range(n))
    exact=n==2*len(columns)
    unique=all(len(bad)==1 for bad in pairs)
    print(label, 'minimal failure',minimal,'equality',exact,'pairs',list(map(sorted,pairs)))
    return minimal, exact, unique

assert examine("attained",[[-2,2,0,0],[0,0,-2,2]]) == (True, True, True)
assert examine("slack",[[-2,2,2],[0,-2,2]]) == (True, False, False)
assert examine("size alone",[[-2,2,2,2],[0,-2,2,0]]) == (False, True, False)
