"""Recompute written incidence from compiled rows, independent of graph builders.
Run from the root of a research workspace. Use --dump for the full raw INDEX;
without it the compressed comparison has top markers but lacks nested spans.
"""
import argparse, collections, gzip, hashlib, itertools, json, sys, time
from pathlib import Path
from functools import lru_cache
from types import SimpleNamespace as Args

repo = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0, str(repo / 'CascadeMemory/consolidation'))
def read(path):
    return json.loads(path.read_bytes())
def digest(seq):
    return hashlib.sha256(json.dumps(seq, separators=(',',':'), sort_keys=True).encode()).hexdigest()

def walk(adj, s, omit=None):
    seen=set()
    fringe=[s]
    while fringe:
        x=fringe.pop()
        if x!=omit and x not in seen:
            seen.add(x)
            fringe.extend(adj[x])
    return seen

def raw(path):
    index=read(path/'INDEX.json')
    units=index['units']
    ready={k:u for k,u in units.items() if u['state']=='ok'}
    print('raw',len(ready),'of',len(units),index['foundation'],(index.get('build') or {}).get('sources'))
    imports={u:[v for v in row.get('imports',()) if v in ready] for u,row in ready.items()}
    data=[]
    for u,row in sorted(ready.items()):
        with open(path/row['dump']) as stream:
            for line in stream:
                d=json.loads(line)
                data.append((u,d))
    return imports,data

def packed(home):
    with gzip.open(home/'comparison/reading.json.gz','rt') as stream:
        doc=json.load(stream)
    print('comparison',doc['facts_digest'],len(doc.get('failures') or []))
    return doc['imports'],[(d['module'],d) for d in doc['rows']]

def project(imports,data,packed_top,cross_unit=False):
    # Import resolution. Refuse ambiguous visible names instead of taking the first.
    by_name=collections.defaultdict(list)
    ambiguous={}
    for i,(u,d) in enumerate(data):
        by_name[d['name']].append(i)
        imports.setdefault(u,[])
    @lru_cache(None)
    def visible(u):
        return walk(imports,u)
    @lru_cache(None)
    def locate(u,n):
        hits=[x for x in by_name.get(n,()) if data[x][0] in visible(u)]
        if len(hits)>1:
            ambiguous[u,n]=hits
        return next(iter(hits),None)
    def generated(d):
        return d['own']['kind']=='generated' if d.get('own') else bool(d.get('auxiliary'))
    parent={}
    spans=collections.defaultdict(dict)
    for i,(u,d) in enumerate(data):
        o=d.get('own',d)
        p=o.get('parent') if o.get('kind')!='authored' else None
        j=locate(u,p) if p else None
        if j!=None and i!=j:
            parent[i]=j
        if d.get('range') and (j is None or data[j][0]!=u):
            a,b,_,c,e,*_=d['range']
            spans[u][i]=((a,c),(b,e))
    # Smallest strictly containing written span; stop once a row is itself nested.
    for u,group in spans.items():
        outer=[]
        for i,(a,b) in sorted(group.items(), key=lambda item:(item[1][0],tuple(-v for v in item[1][1]),data[item[0]][1]['name'])):
            outer=[k for k in outer if group[k][1]>=a]
            p=next((k for k in reversed(outer) if group[k][1]>=b and group[k]!=(a,b)),None)
            if p!=None:
                parent[i]=p
            elif not generated(data[i][1]):
                outer.append(i)
    def top(i,u,d):
        if packed_top:
            return 'closure' in d
        return not generated(d) and d['kind'] not in {'constructor','recursor','quot'} and (i not in parent or data[parent[i]][0]!=u)
    tops={i:d['name'] for i,(u,d) in enumerate(data) if top(i,u,d)}
    assert len(tops)==len(set(tops.values()))
    def root(i,local):
        seen=set()
        while i not in tops and i in parent:
            if i in seen:
                raise ValueError(('owner cycle',i))
            seen.add(i)
            j=parent[i]
            if local and data[j][0]!=data[i][0]:
                break
            i=j
        return i if i in tops else None
    dest=[root(i,False) for i in range(len(data))]
    out={n:{} for n in tops.values()}
    cross=collections.Counter()
    unknown=collections.Counter()
    outside=collections.defaultdict(set)
    for i,(u,d) in enumerate(data):
        h=root(i,True)
        if h is None:
            unknown['no local owner']+=1
            h=dest[i]
            if h is None:
                unknown['no global owner']+=1
                continue
        key=tops[h]
        kind=data[h][1]['kind']
        body=4 if kind=='theorem' else 2
        parts=[(1,d['type']),(body,d.get('value'))]+[(1,c) for c in d.get('ctors') or []]
        for role,part in parts:
            if i!=h and d['kind'] not in ('constructor','recursor'):
                role=1 if kind in ('inductive','structure') else body
            for n in (part or {}).get('c',[]):
                j=locate(u,n)
                if j is None:
                    if data[h][0]==u or cross_unit:
                        outside[key].add(n)
                    continue
                k=dest[j]
                if k is None or k==h:
                    continue
                v=tops[k]
                if data[h][0]!=u and not cross_unit:
                    cross[key,v]|=8*role
                else:
                    out[key][v]=out[key].get(v,0) | role*(1 if i==h else 8)
    for edges in out.values():
        for n,b in edges.items():
            edges[n]=(b&7)+8*((b>>3)&~b)
    conflicts=[(k,[tops.get(dest[x]) for x in hits]) for k,hits in ambiguous.items() if len({dest[x] for x in hits})>1]
    print("ambiguous module/names",len(ambiguous),"projected conflicts",len(conflicts),conflicts[:2])
    assert not conflicts
    extra=[(x,y,b) for (x,y),b in cross.items() if y not in out[x]]
    print('constants',len(data),'written',len(tops),'outside',sum(map(len,outside.values())),dict(unknown),'cross-unit pairs',len(cross),'new',len(extra),sorted(extra)[:3])
    def layer(b): return (b|b>>3)&7
    new_roles=[(x,y,out[x][y],b) for (x,y),b in cross.items() if y in out[x] and layer(b)&~layer(out[x][y])]
    print('existing pairs gaining roles',len(new_roles),sorted(new_roles)[:3])
    return out

def compare(out,g):
    observed={n:{g.names[j]:b for j,b in g.out[i].items()} for i,n in enumerate(g.names)}
    a={(n,m,b) for n in out for m,b in out[n].items()}
    b={(n,m,r) for n in observed for m,r in observed[n].items()}
    print('typed',len(a),len(b),'names xor',len(set(out)^set(observed)),'control only',len(a-b),sorted(a-b)[:3],'instrument only',len(b-a),sorted(b-a)[:3])
    return a==b and out.keys()==observed.keys()

def reverse(out):
    into={x:set() for x in out}
    for x,targets in out.items():
        for y in targets:
            into[y].add(x)
    return into

def direct(out,into,factors):
    pop=set.intersection(*(walk(into,f) for f in factors))
    # Frontier is minimal modulo mutual reachability.
    front=[]
    for m in sorted(pop):
        if not (set(out[m]) & pop - walk(into,m)):
            front.append(m)
    details=[]
    for m in front:
        carry=walk(into,m)
        details.append((m,len(carry),{f:len(carry & walk(into,f,m)) for f in factors if f!=m}))
    return pop,sorted(details,key=lambda t:(-t[1],t[0]))

def verify(out,g,pairs):
    import iv_candidate as impl
    into=reverse(out)
    checks=[]
    for fac in pairs:
        pop,details=direct(out,into,fac)
        print('joint',fac,len(pop),len(details),details[:3])
        if hasattr(impl,'cmd_joint'):
            a=Args(names=fac,layers=impl.LAYERS,direct_only=False,minimal=len(out),offset=0,limit=len(out),out=None)
            ans=impl.cmd_joint(g,a)
            got=[(r['name'],r['carries'],r['of_those_reach_a_factor_without_it']) for r in ans.get('minimal',[])]
            assert {r['name'] for r in ans.get('items',[])}==pop
            assert got==details,got[:2]
        for name in fac:
            i=g.at[name]
            for table,other in [(out,g.out),(into,g.into)]:
                assert walk(table,name)=={g.names[j] for j in impl.reach(other,[i])}
            users=walk(into,name)
            # Delete candidate, recompute reach. Vertices lost besides candidate are intercepted.
            cuts={k:len(users-walk(into,name,k))-1 for k in users-{name}}
            real={k:v for k,v in cuts.items() if v}
            print('factor',name,len(walk(out,name))-1,len(users)-1,'gates',len(real),sorted(real.items(),key=lambda t:(-t[1],t[0]))[:4])
            checks.append((name,sorted(users),sorted(real.items())))
            if hasattr(impl,'cmd_gates'):
                check_gates(impl,g,name,real)
    print('control',digest(checks))

def check_gates(impl,g,name,real):
    a=Args(name=name,of=None,layers=impl.LAYERS,direct_only=False,offset=0,limit=len(g.names),out=None,min=1,max=None)
    ans=impl.cmd_gates(g,a)
    got={r['name']:r['carries'] for r in ans['items']}
    assert got==real,(len(got),len(real),list(set(got.items())^set(real.items()))[:6])
    for n,v in ans['gates_carrying_at_least'].items():
        assert sum(x>=int(n) for x in real.values())==v
    print('gates pass',len(real))

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--dump',type=Path)
    a.add_argument('--edition',type=Path,default=Path('/lab/corpus/current'))
    a.add_argument('--published',action='store_true')
    a.add_argument('--probe',action='store_true')
    a.add_argument('--additional',nargs='+')
    args=a.parse_args()
    home=args.edition.resolve()
    print('home',home)
    doc=read(home/'EDITION.json')
    man=read(home/'graph/manifest.json')
    print('source',doc['revision'],doc['foundation_build'],doc.get('sources'),'view',man['view'],man['inputs']['references'])
    if args.probe:
        for name in ['comparison/reading.json.gz','facts/facts.jsonl','graph/uses.json','incidence','reader']:
            print(name,(home/name).exists())
        return
    start=time.monotonic()
    if args.published:
        # Secondary control of algorithms alone, using the published adjacency as input.
        names=read(home/'graph/names.json')['names']
        adj=read(home/'graph/uses.json')['uses']
        out={n:dict(zip((names[j] for j in itertools.accumulate(row[::2])),row[1::2],strict=True)) for n,row in zip(names,adj,strict=True)}
    elif args.dump:
        out=project(*raw(args.dump),False)
    else:
        out=project(*packed(home),True)
    print('read_s',round(time.monotonic()-start,3),'typed digest',digest(out))
    import iv_candidate as impl
    g=impl.from_edition(home)
    if args.dump:
        print('raw names absent from edition',len(out.keys()-g.at.keys()))
        drop=[(n,g.names[j]) for n in out for j in g.out[g.at[n]] if g.names[j] not in out]
        print('omitted outbound',len(drop),drop[:2])
        assert not drop
        pos={n:i for i,n in enumerate(out)}
        g=impl.Graph(list(out),[g.rows[g.at[n]] for n in out],[{pos[g.names[j]]:b for j,b in g.out[g.at[n]].items()} for n in out],dict(layers='exact',units_left_out={'outside':'restricted to compiled subset'}))
    if not compare(out,g):
        print('projection differs: no certificate')
        return
    pairs=[['Form.Pres.ups','Form.Pres.hasChild_of_parentOf'],['Cascade.Answer.Field','Cascade.Language.Signature']]
    if args.additional:
        pairs.append(args.additional)
    verify(out,g,pairs)
    print('elapsed_s',round(time.monotonic()-start,3))

if __name__=='__main__': main()
