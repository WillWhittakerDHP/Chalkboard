import sys, collections, json, os, pathlib, time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import iv_graph as iv, iv_candidate as d
import tree, finder
home=d.EDITION.resolve()
g=d.from_edition(home)
out={n:{g.names[j]:b for j,b in g.out[i].items()} for i,n in enumerate(g.names)}
path='State/Present/JointSets.lean'
which='Cascade.State.Present.JointSets.'
def small(n):return n.rsplit('.',1)[-1]
def census(a):
    ps=collections.defaultdict(set)
    for x,edges in a.items():
        if which in x:
            for f,b in edges.items():
                if b in (4,32): ps[f].add(x)
    users=iv.reverse(a)
    names={small(i):i for i in a if which in i}
    def hit(k):
        f=names[k]
        return iv.walk(users,f)
    for k in ['leaving_union_add_inter','confined_add','confined_erase','tight_union']:
        if k in names:print(k,'direct',sorted(map(small,users[names[k]])),'inclusive',len(hit(k)))
    print('joint',len(hit('leaving_union_add_inter')&hit('confined_add')))
    return ps
new=iv.project(*iv.raw(finder.DUMP),False)
old={n:out[n] for n in new if n in out}
assert not any(f not in old for e in old.values() for f in e)
print('inserted',list(new.keys()-old.keys()))
print('removed',[k for k in out if which in k and k not in new])
assert all(n in new for n in out if which in n)
for n in new:
    if new[n]!=old.get(n,{}):
        print('row',small(n),'added',sorted((small(t),b) for t,b in new[n].items()-old.get(n,{}).items()),'removed',sorted((small(t),b) for t,b in old.get(n,{}).items()-new[n].items()))
census(out)
overlay=out|new
census(overlay)
reads=iv.reverse(overlay)
for n in new:
    if n.endswith('.tight_union'):
        users=iv.walk(reads,n)
        print('clients',sorted(map(small,users-{n})))
        # Number of routes to the two proof lemmas, stopping at the target.
        for t in (x for x in old if x.endswith(('.leaving_union_add_inter','.confined_add')) and which in x):
            def paths(a):
                reach=iv.walk(iv.reverse(a),t)
                @iv.lru_cache(None)
                def count(i):
                    return 1 if i==t else sum(count(k) for k in a[i] if k in reach)
                return [(small(u),count(u)) for u in sorted(users-{n})]
            before,after=paths(out),paths(overlay)
            print('routes',small(t),before,after==before)
print('control digest',iv.digest(new))
if '--clean' in sys.argv:
    import tempfile,subprocess
    with tempfile.TemporaryDirectory(dir=tree.DATA) as work:
        temp=Path(work).resolve()
        env=dict(os.environ,CASCADE_CONSOLIDATION_DATA=str(temp),CASCADE_CONSOLIDATION_BUILD=str(temp/'build'))
        for file,args in [('tree.py',['build','--only',path,'--dependents','--quiet','-j','2']),('finder.py',['dump','-j','2'])]:
            subprocess.run([sys.executable,str(Path(tree.__file__).resolve().parent/file),*args,'--expect-build','1.1.0+lean4.36.0-4606f100212386d3'],env=env,check=True)
        clean=iv.project(*iv.raw(temp/'dump'),False)
        mismatch=[x for x in clean if new.get(x)!=clean[x]]
        print('clean',len(clean),len(mismatch),mismatch[:4],iv.digest(clean))
        assert not mismatch
        print('clean equals incremental on clean domain')
