"""Live checks on a selected candidate from IV/iv_candidate.py."""
import sys, json
from pathlib import Path
from types import SimpleNamespace as Opt
sys.path.insert(0,str(Path(__file__).resolve().parent))
import iv_graph as IV, iv_candidate as d
g=d.from_edition(d.EDITION.resolve())
print('edition',d.identity(g))
def keyed(L=d.LAYERS,**more):
    return Opt(layers=L,direct_only=False,show=100,offset=0,out=None,limit=len(g.names),**more)
a,b,c='Cascade.Answer.Field','Cascade.Correspondence.Harel.mem_entryMultiset','Audit.isLibraryModule'
opts=keyed(a=a,b=b,c=c,vacant=True)
rep=d.cmd_exchange(g,opts)
adj=g.view()
def support(x):
    return set().union(*(IV.walk(adj,y) for y in adj[g.at[x]]))
B=support(b)
assert not support(a)
assert rep['without_one']==len(rep['items'])
bad=[]
from functools import lru_cache
@lru_cache(4096)
def close(n): return IV.walk(adj,g.at[n])
for row in rep['items']:
    C=support(row['c'])
    assert not C&B
    expected=C|B
    listed=row['nearest_prerequisites']
    generated=set().union(*(close(n) for n in listed))
    if not row['they_and_what_they_rest_on_are_all_of_it'] or not generated<=expected or (generated!=expected and not row.get('not_all_listed')):
        bad.append(row['c'])
    if row['c']==c:
        print('recovery',len(expected),len(generated),listed)
print('all vacant',rep['without_one'],'truncated',sum(bool(r.get('not_all_listed')) for r in rep['items']),'bad',len(bad),bad[:2])
assert not bad
del rep
opts.show=1
row=next(r for r in d.cmd_exchange(g,opts)['items'] if r['c']==c)
print('truncated',row)
assert row['not_all_listed'] and row['nearest_prerequisites_count']==2
u,v,t=['Cascade.Answer.'+i for i in ['jointSlotsExec_decline','jointSlotsExec_answer_iff','jointSlotsDecline']]
def counts(x,y,L=d.LAYERS,first=None):
    return d.cmd_counts(g,keyed(L,name=x,other=y,first=first,inclusive=False,min=1))
def check_counts(L,first):
    r=counts(u,v,L,first)
    maps=[]
    for name in (u,v):
        # Direct first-edge decomposition; later edges follow L. These terms are finite.
        a=g.view(L)
        start=g.view(first or L)[g.at[name]]
        @lru_cache(None)
        def paths(i):
            from collections import Counter
            row=Counter({i:1})
            for j in a[i]: row.update(paths(j))
            return row
        from collections import Counter
        m=Counter()
        for i in start: m.update(paths(i))
        maps.append(m)
    x,y=maps
    assert {g.at[z['name']]:int(z['routes']) for z in r['items']}==x
    assert all(int(z['there'])==y[g.at[z['name']]] for z in r['items'])
    assert int(r['with']['inner_product'])==sum(k*y[i] for i,k in x.items())
    print(L,first,[m[g.at[t]] for m in maps],len(x),sum(x.values()),sum(1 for j in x.keys()|y.keys() if x[j]!=y[j]))
for L,first in [(d.LAYERS,None),(d.LAYERS,['statement']),(['statement'],None)]:check_counts(L,first)
def respond(rules,scope=None,L=d.LAYERS):
    return d.cmd_respond(g,keyed(L,inside=scope,ban=[json.dumps(r) if isinstance(r,dict) else r for r in rules],bans=None,class_of=None,draw=0))
res=respond([dict(to=t,routes=k,**opts) for opts in [{},{'first':'statement'}] for k in (1,2)])
print('bans',res['bans'])
K='Cascade.Family.Expansion.Refinement.resolves_pair_iff_kernel'
C='Cascade.Inquiry.Schema.Bridge.Residual.resolves_pair_iff_cells'
res=respond([K,C,{'all':[K,C]},{'any':[K,C]}])
a,b,both,either=[z['bars'] for z in res['bans']]
print('named policies',a,b,both,either)
assert either==a+b-both
# Distinguish per-coordinate unknown from a missing route in the full graph.
v='Cascade.Correspondence.Harel.mem_entryMultiset'
w='Cascade.Correspondence.Harel.mem_entryMultisetList'
r=counts(v,w)
print('circular',r['not_defined'],r['with']['not_defined'],r['not_defined_names'][:3])
z=counts('Audit.isLibraryModule',v)
print('mixed',z['with'])
