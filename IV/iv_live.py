"""Controls on the current published graph. Select by structural criteria before reading labels."""
import sys, json, collections, itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from iv_graph import Args, walk, digest, direct, reverse
import iv_candidate as d
home=d.EDITION.resolve()
g=d.from_edition(home)
print(home,d.identity(g))
out={n:{g.names[j]:b for j,b in g.out[i].items()} for i,n in enumerate(g.names)}
into=reverse(out)
def restricted(f,k):
    todo=[f]
    seen=set()
    while todo:
        x=todo.pop()
        if x not in seen:
            seen.add(x)
            todo.extend(y for y in into[x] if (y,x) not in k)
    return seen

# Cycle counterexample on the actual graph. Prefer an immediate two-cycle.
mutual=sorted((x,y) for x in out for y in out[x] if x<y and x in out[y])
print('mutual',len(mutual))
if mutual:
    x,y=min(mutual,key=lambda p:len(walk(into,p[0])))
    a=Args(names=[x,y],layers=d.LAYERS,direct_only=False,minimal=10,offset=0,limit=5,out=None)
    print('joint on',x,y,len(walk(into,x)),out[x][y],out[y][x])
    try: print('result',str(d.cmd_joint(g,a))[:200])
    except (IndexError,d.Refused) as e: print(type(e).__name__,str(e)[:220])
# A direct edge with no other route.
for x,y in [('Form.Pres.point_bottom','Form.Pres.hasChild_of_parentOf')]:
    print('sole edge',x,y,out[x][y],x not in restricted(y,{(x,y)}))
    print('reply',d.cmd_gates(g,Args(name=y,of=x,layers=d.LAYERS,direct_only=False)))
# Enumerate all pairs of distinct proof-only direct uses of the same target,
# across written theorems in the State development. Single loss is measured
# by removing that edge only; double loss by recomputing from the intact graph.
users=collections.defaultdict(set)
for i,row in enumerate(g.rows):
    if row['kind']=='theorem' and (row.get('module') or '').startswith('CascadeMemory.State.'):
        x=g.names[i]
        for f,b in out[x].items():
            if b in (4,32): users[f].add(x)
print('proof targets',len(users),sum(map(len,users.values())))
summary=[]
for f,group in users.items():
    if len(group)<2:
        continue
    pop=walk(into,f)
    losses={x:pop-restricted(f,{(x,f)}) for x in group}
    for x,y in itertools.combinations(sorted(group),2):
        both=pop-restricted(f,{(x,f),(y,f)})
        extra=both-(losses[x]|losses[y])
        assert losses[x]|losses[y]<=both
        summary.append((len(extra),len(both),len(losses[x]),len(losses[y]),x,y,f,sorted(extra)))
print('pairs',len(summary),'synergy',sum(1 for r in summary if r[0]),'digest',digest(sorted(summary)))
for r in sorted(summary,reverse=True)[:3]:
    print('rank',r[:7],r[-1][:2])
if summary:
    x,y,f=max(summary)[4:7]
    p,ms=direct(out,into,[x,y])
    print('top pair joint',len(p),len(ms),ms[:2])
    for n in (x,y):
        print('top proof',n,out[n])
    a=Args(names=[x,y],layers=d.LAYERS,direct_only=False,minimal=20,offset=0,limit=10,out=None)
    got=d.cmd_joint(g,a)
    assert got['together']==len(p)
    print('instrument',got.get('minimal',[])[:2])
