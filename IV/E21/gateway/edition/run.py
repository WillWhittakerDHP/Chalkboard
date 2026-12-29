"""All reported gateway responses go through a real trials.gate and the selected app wrapper."""
from harness import (FIXED,HERE,S,SRC,PREV,PINS,PIN,OTHER,THIRD,Y,Z,x,ED,F,CA,CO,LE,OP,I,C,
                     call,counts,sw,e,put,publish,arm,fired,rename,log,switches)
import asyncio, hashlib, json
from contextlib import contextmanager

ROUTES={
    'trace':('trace_dependencies',dict(name=x,direction="used_by")),
    'inspect':('inspect_definition',dict(name=x)),
    'words':('search_theorems',dict(query='yarrow zebra mint',match='words')),
    'landscape':('landscape',{}),
    'development':('development',dict(name='Pan')),
    'group':('development',dict(name='Pan',group='Sample')),
    'changes':('get_active_foundation',dict(changes="all")),
    'leads':('opening_leads',dict(commission='fixture',participant_id="architect-1",kind='family',scope=[])),
    'scope':('opening_leads',dict(commission='fixture',participant_id="architect-1",kind='family',scope=[Z+'1'])),
    'ask':('existing',dict(coverage=True))}
NORMAL=[k for k in ROUTES if k!='scope']
FACT="facts/facts.jsonl"
COMP="comparison/edition.json"
TRIGGERS=dict(trace=FACT,inspect=FACT,words=FACT,landscape="views/landscape.md",
              development="views/developments/Pan.md",group="views/developments/Pan.groups.json",
              changes=COMP,leads="leads/leads.json",scope=FACT,ask="index/META.json")
MINT='Cascade.Pan.Mint'
keys={'old':(PIN,Y),'new':(OTHER,Z),'third':(THIRD,MINT)}
@contextmanager
def world():
    with e.fixture_root() as root:
        ED._CACHE.clear()
        F._CACHE.clear()
        OP._LAST.clear()
        for cid in PINS:
            put(LE._file(cid,'architect-1'),dict(first=True,independent=False,scope=[],named=True,told=[]))
        yield root
        fired()

async def read(route,cid=None,transport='mcp',**overrides):
    tool,defaults=ROUTES[route]
    args={**defaults,**overrides}
    if cid: args["commission"]=cid
    r=await call(tool,args,transport)
    if route=='inspect': return r['corpus']
    return r

def check(route,v,key,cid=None,rev=None,current=True):
    """Test stamp, unique corpus marker, graph availability and the actual comparison inputs independently."""
    built,marker=keys[key]
    s=e.stamp(v)
    assert s['edition']==key and s['revision']==(PINS.get(cid) or rev or built), (route,v)
    assert s['generated_at']==key and s['foundation_build']=='B' and s['state']=='served'
    assert bool(s.get('pinned'))==bool(cid) and s['current'] is current, (cid,route,v)
    target=[marker+'1',marker+'2']
    expected={'trace':target,'inspect':target,'words':target,'landscape':key,'development':key,'group':key,
         'leads':([key],None),'scope':([key],None) if key=='new' else ([],[Z+'1']),
         'changes':(s['revision'] if FIXED else built,[key],target[:1]),'ask':built}[route]
    assert e.body(route,v)==expected,(route,v,expected)
    if route=='trace': assert v['complete']==(key=='old') and v['count']==2 and not v['truncated']
    if route=='inspect': assert ('users_not_complete' in v)==(key!='old')
    if route=='changes':
        assert v['added']['written']==v['added']['here']==v['prospective']['additions']==1
        assert v['changes'][0]['statement']==hashlib.md5((marker+'1').encode()).hexdigest()
        assert v['prospective']['label'].endswith(v['prospective']['revision'][:12])
    return dict(route=route,commission=cid,stamp=s,body=e.body(route,v))

async def rotations():
    out=[]
    cases=list(TRIGGERS.items())+[('changes',FACT),('changes','facts/FACTS.json'),('trace','graph/uses.json'),
          ('inspect','graph/manifest.json'),('words','facts/wanted.json'),('changes','EDITION.json')]
    for route,path in cases:
        with world() as root:
            arm(root/'editions/old'/path,lambda:publish(root,'new'))
            v=await read(route)
            fired()
            after=await read(route)
            check(route,v,'old',current=False)
            check(route,after,'new')
            out.append(dict(route=route,trigger=path,during=v,after=after))
    log('rotations',out)
    print('gated additional rotations',len(out),'including changes',sum(z['route']=='changes' for z in out))

async def renames():
    out={}
    with world() as root:
        before={r:await read(r) for r in NORMAL}
        for r,v in before.items(): check(r,v,'old')
        warm_f=F._CACHE[str(root/'editions/old/facts')]
        compare=(root/'editions/old'/COMP).read_bytes()
        rename(root)
        assert compare==(root/'editions/old'/COMP).read_bytes()
        warm={r:await read(r) for r in NORMAL}
        assert warm_f is F._CACHE[str(root/'editions/old/facts')]
        F._CACHE.clear()
        ED._CACHE.clear()
        OP._LAST.clear()
        cold={r:await read(r) for r in NORMAL}
        for r in NORMAL:
            for value in [warm[r],cold[r]]:
                check(r,value,'old',rev=OTHER)
                assert (r=='changes' and FIXED and value['changes']==before[r]['changes']) or e.body(r,value)==e.body(r,before[r])
        out.update(before=before,warm=warm,cold=cold)
        out['unpaged_after']=await call("get_active_foundation",{})
        assert out['unpaged_after']['prospective']==warm['changes']['prospective']
        print('same-key rename stamps',len(warm),'warm +',len(cold),'cold; changes prospective vs from',
              warm['changes']['prospective']['revision'][:12],warm['changes']['from']['revision'][:12])
    out['during']={}
    for route,path in TRIGGERS.items():
        with world() as root:
            arm(root/'editions/old'/path,lambda:rename(root))
            mid=await read(route)
            fired()
            post=await read(route)
            check(route,mid,'old')
            check(route,post,'old',rev=OTHER)
            out['during'][route]=dict(mid=mid,after=post)
    log('rename',out)
    print('rename inside call',len(out['during']),'old then re-named stamp')

async def pins():
    out={k:[] for k in ('concurrent','rotate','missing','shared','rebind')}
    p,q='CT-01','CT-02'
    with world() as root:
        e.bind(root,{PIN:'old',OTHER:'new'})
        for live in ['old','new','old']:
            publish(root,live)
            combos=[(c,r) for c in (p,q,None) for r in NORMAL]
            results=await asyncio.gather(*(read(r,c) for c,r in combos))
            for (cid,r),v in zip(combos,results):
                key={p:'old',q:'new',None:live}[cid]
                out['concurrent'].append(dict(live=live,**check(r,v,key,cid)))
    for route in NORMAL:
        with world() as root:
            e.bind(root,{PIN:'old'})
            arm(root/'editions/old'/TRIGGERS[route],lambda:publish(root,'new'))
            v=await read(route,p)
            fired()
            out['rotate'].append(check(route,v,'old',p))
            check(route,await read(route),'new')
    with world() as root:
        # A real committed-index fallback marker and warmed production facts are available throughout.
        put(C.REPO_SNAPSHOT/CO.DIR/'META.json',dict(schema=CO.SCHEMA,source={'revision':'committed'},files=[]))
        for r in NORMAL: check(r,await read(r),'old')
        for state,row in [('absent',None),('failed',dict(state='failed',error='fixture')),
                          ('missing',dict(state='ok',edition='missing')),('deferred',dict(state='deferred'))]:
            put(root/'pinned.json',{OTHER:row} if row else {})
            for r in NORMAL:
                try: v=await read(r,q)
                except C.GatewayError as exc:
                    assert r!='changes' and (isinstance(exc,C.NotFound) if r in ('trace','inspect') else 'production corpus is not read' in str(exc)),(r,exc)
                    result=str(exc)
                else:
                    assert r=='changes' and v.get('absent') and v['changes']==[],(r,v)
                    result=v
                out['missing'].append(dict(state=state,route=r,result=result))
                check(r,await read(r),'old')
    with world() as root:
        e.bind(root,{PIN:'old',OTHER:'old'})
        for phase in ('initial','renamed'):
            if phase=='renamed': rename(root)
            for cid in (q,p,None,q):
                for r in NORMAL:
                    v=await read(r,cid)
                    out['shared'].append(dict(phase=phase,**check(r,v,'old',cid,rev=PIN if phase=='initial' else OTHER)))
    # A pin that becomes unavailable during this call must be absent on the next call.
    for route in NORMAL:
        with world() as root:
            publish(root,'new')
            e.bind(root,{PIN:'old'})
            arm(root/'editions/old'/TRIGGERS[route],lambda:e.bind(root,{}))
            v=await read(route,p)
            fired()
            out['rebind'].append(check(route,v,'old',p))
            try: a=await read(route,p)
            except C.GatewayError: assert route!='changes'
            else: assert route=='changes' and a['changes']==[] and a['absent']
            check(route,await read(route),'new')
    log('pins',out)
    print('pin isolation', {k:len(v) for k,v in out.items()})
    for phase in ('initial','renamed'):
        diff=[v['commission'] for v in out['shared'] if v['phase']==phase and v['route']=='changes' and v['stamp']['revision']!=v['body'][0]]
        print('shared-key changes with different prospective revision',phase,diff)

async def release_hit():
    """Switch inside inspection's release probe. The consolidation lookup runs afterward."""
    out=[]
    for transport in ('mcp','rest'):
        for cid in (None,'CT-01'):
            with world() as root:
                e.bind(root,{PIN:'old'})
                idx=C.DIRECTORY/'B/declarations.jsonl'
                idx.write_text(json.dumps(dict(name=x,module='Cascade.Pan.Basic',kind='def',package='cascade-local'))+'\n')
                for key in ('old','new'):
                    ix=root/'editions'/key/'index'
                    put(ix/'META.json',dict(schema=CO.SCHEMA,source=dict(revision=keys[key][0]),files=['families.json']))
                    put(ix/'families.json',{key:dict(members=[dict(name=x)])})
                events=[]
                async def probe(ident,code,timeout=900):
                    assert timeout==900
                    if not events:
                        assert ED.key()=='old'
                        publish(root,'new')
                        assert ED.key()=='old'
                        events.append('switch')
                    return dict(found=True,name=x,kind='def',value='3',references_complete=True),0,{}
                orig=I._probe
                I._probe=probe
                try:
                    args={'name':x,**({'commission':cid} if cid else {})}
                    mid=await call('inspect_definition',args,transport)
                    assert events
                    after=await call('inspect_definition',{'name':x},transport)
                finally: I._probe=orig
                for v,key,c in [(mid,'old',cid),(after,'new',None)]:
                    check('inspect',v['corpus'],key,c)
                    assert v['complete'] and v['consolidation']['families'][0]['id']==key
                    assert v['consolidation']['indexed_revision']==keys[key][0]
                out.append(dict(transport=transport,commission=cid,during=mid,after=after))
    log('release_hit',out)
    print('inspection probe + later consolidation',len(out))

async def main():
    await switches()
    await release_hit()
    await rotations()
    await renames()
    await pins()
    from edges import run_edges
    mismatch,retirement=await run_edges()
    assert (mismatch,retirement)==(([],[]) if FIXED else (['shared_pin','warm','cold'],['changes']))
    assert counts['mcp']+counts['rest']==counts['ordinary']+counts['pinned']
    print('all gated',dict(counts))
if __name__=='__main__': asyncio.run(main())
