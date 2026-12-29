"""Test reconstruction on occupied supports vs vacant exchanges."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from iv_graph import walk, Args
import iv_candidate as d
g=d.from_edition(d.EDITION.resolve())
print(d.identity(g))
adj=g.view()
a='Cascade.Answer.Field'
b='Cascade.Correspondence.Harel.mem_entryMultiset'
def strict(n):
    return set().union(*(walk(adj,x) for x in adj[g.at[n]]))
ab=strict(b)
assert not strict(a) and g.at[b] in ab
c=next(x for i,x in enumerate(g.names) if len(adj[i])==1 and not adj[adj[i][0]] and not ab.intersection(adj[i]) and i not in ab)
opt=Args(a=a,b=b,c=c,layers=d.LAYERS,direct_only=False,check=None,near=2,clamp=False,show=50,vacant=True,out=None,limit=len(g.names),offset=0)
r=d.cmd_corner(g,opt)
co=ab|strict(c)
got={k:r[k] for k in ['exact','closed','support','nearest_prerequisites_count','they_and_what_they_rest_on_are_all_of_it']}
names=[row["name"] for row in r['nearest_prerequisites']]
print(a,b,c,got,names)
restored=set().union(*(walk(adj,g.at[n]) for n in names))
print('missing',len(co-restored),b,g.at[b] in co-restored,'matches',len(r['declarations_resting_on_exactly_this']))
assert len(co)==r['support'] and all(strict(g.names[i])<=co for i in co)
if not r['declarations_resting_on_exactly_this']:
    ex=d.cmd_exchange(g,opt)
    print('vacant',ex['without_one'],next(i for i in ex['items'] if i['c']==c))
