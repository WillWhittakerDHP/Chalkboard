"""Check only the reviewed, corrected kernel in an isolated Linux process."""
import argparse
import ast
import collections
import hashlib
from itertools import combinations
from pathlib import Path
import resource
import signal

def load(source):
    env = dict(collections=collections)
    tree = ast.parse(source)
    for name in ('reach', 'back', 'smallest_cut'):
        func, = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == name]
        exec(compile(ast.Module(body=[func], type_ignores=[]), 'dependencies.py', 'exec'), env)
    return env

def minimum(graph, starts, goals, free):
    # Delete each possible subset in cardinality order and close the remaining
    # relation to a fixed point. Independent of flow and the production BFS.
    for k in range(len(free)+1):
        cuts = []
        for group in combinations(sorted(free), k):
            left = set(range(len(graph))).difference(group)
            seen = set(starts)
            while True:
                more = {v for u in seen for v in graph[u] if v in left} - seen
                if not more:
                    break
                seen |= more
            if seen.isdisjoint(goals):
                cuts.append(frozenset(group))
        if cuts:
            return cuts
    return []

def verify(graph, starts, goals, keep, answer):
    free = set(range(len(graph))).difference(starts, goals, keep)
    valid = minimum(graph, starts, goals, free)
    cut, paths = answer
    assert (cut is None) == (not valid)
    if valid:
        assert len(set(cut)) == len(cut) == len(paths)
        assert frozenset(cut) in valid
    else:
        assert len(paths) == 1
    used = set()
    for path in paths:
        assert path and path[0] in starts and path[-1] in goals
        assert len(path) == len(set(path))
        assert all(b in graph[a] for a,b in zip(path, path[1:]))
        internal = set(path) & free
        if not valid:
            assert not internal
        else:
            assert len(internal.intersection(cut)) == 1
            assert not used.intersection(internal)
            used |= internal
    return 'protected' if not valid else 'separated' if not cut else 'tied' if len(valid)>1 else 'unique'

def cases(suite):
    if suite == 'single':
        spec = [([0],[3],k) for k in ([],[1],[2],[1,2])]
    else:
        spec = [([1,0],[3],[]),([0],[3,2],[]),([1,0],[3,2],[]),([0,1],[1,3],[])]
    edges = [(i,j) for i in range(4) for j in range(4) if i!=j]
    for mask in range(1<<len(edges)):
        graph = [[] for _ in range(4)]
        for k,(i,j) in enumerate(edges):
            if mask & (1<<k):
                graph[i].append(j)
        for args in spec:
            yield graph, *args
    if suite == 'multi':
        for graph,starts,goals,keep in (
                ([[1,2],[3],[3],[]],[0],[3],[2]),
                ([[2,1],[3],[3],[]],[0],[3],[1]),
                ([[2],[2],[3,4],[5],[6],[],[]],[0,1],[5,6],[2]),
                ([[1,2],[3,4],[3],[5],[5],[]],[0],[5],[]),
                ([[1],[2],[3],[4],[]],[0],[4],[]),
                ([[1],[2],[0,3],[]],[0],[3],[]),
                ([[1],[2],[0,3],[]],[0],[3],[1,2])):
            for rev in (False,True):
                yield [row[::-1] if rev else row[:] for row in graph], starts, goals, keep

def main():
    resource.setrlimit(resource.RLIMIT_AS,(256<<20,256<<20))
    signal.alarm(5)
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path)
    p.add_argument('suite',choices=['single','multi'])
    p.add_argument('--candidate',action='store_true')
    a=p.parse_args()
    src=a.source.read_bytes()
    digest=hashlib.sha256(src).hexdigest()
    if not __debug__ or not a.candidate or digest!="8ea60630b2e89529974ccc8f5bb518ee3456607646b467a6c29d0a7b58409bc4":
        p.error('use the exact corrected candidate and enable assertions')
    solve=load(src)['smallest_cut']
    counts=collections.Counter()
    for args in cases(a.suite):
        result=solve(*args)
        try:
            counts[verify(*args,result)]+=1
        except AssertionError:
            print(args,result)
            raise
    print(digest,a.suite,'candidate' if a.candidate else 'wrapped',sum(counts.values()),dict(counts))

if __name__ == '__main__':
    main()
