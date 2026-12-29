"""Fixture-only provenance probes. No service dispatch, network or external process."""
import sys, asyncio, json, os, tempfile, hashlib, importlib.util
from pathlib import Path
from types import SimpleNamespace as NS
from contextlib import contextmanager
ROOT=Path(__file__).resolve().parent
D=ROOT/('base' if sys.argv[1]=='base' else '.')
sys.path.insert(0,str(D/'candidate'))
from repro import C, ED, F, A, I, OR, fixture, x
assert __debug__
arm=None
def audit(event,args):
    global arm
    if event in ('socket.connect','socket.bind','subprocess.Popen','os.system'):
        raise AssertionError(event)
    if arm and event=='open' and str(args[0])==str(arm[0]):
        fn=arm[1]
        arm=None
        fn()
sys.addaudithook(audit)
# Reuse only pure fixture preparation functions from the original switch suite.
import ast
tree=ast.parse((D/'switch.py').read_text())
tree.body=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in ('setup','release','publish')]
exec(compile(tree,'switch.py','exec'))
C.STATE=D/'scratch-state'
C.foundation_identity=lambda name:dict(status='verified-build',build_id='B',release='r')
sys.modules['gateway.sweep']=NS()
def module(n):
    rel='CascadeServer/gateway/cascade_gateway/'+n+'.py'
    m=json.loads((D/'sources.json').read_text())['files']['candidate']
    if rel in m:
        path=D/'source/candidate'/rel
        sha=m[rel]
    else:
        path=ROOT/'source/candidate'/rel
        sha=json.loads((ROOT/'helpers.json').read_text())[rel]
    content=path.read_bytes()
    assert hashlib.sha1(b'blob '+str(len(content)).encode()+b'\0'+content).hexdigest()==sha
    name='gateway.'+n
    spec=importlib.util.spec_from_file_location(name,path)
    mod=importlib.util.module_from_spec(spec)
    sys.modules[name]=mod
    spec.loader.exec_module(mod)
    return mod
Q,CA,ID,LE,W,CO=[module(n) for n in ('questions','candidates','identity','leads','words','consolidation')]
Y='Cascade.Pan.Yarrow'
Z='Cascade.Pan.Zebra'
PIN='1'*40
OTHER='2'*40
def put(path,value):
    path.parent.mkdir(exist_ok=True,parents=True)
    t=path.with_suffix('.pending')
    t.write_text(json.dumps(value))
    os.replace(t,path)
def bind(root,rows):
    put(root/'pinned.json',{r:{'state':'ok','edition':k} for r,k in rows.items()})
def revision(d,rev):
    path=d/'EDITION.json'
    put(path,{**json.loads(path.read_text()),'revision':rev})
def add(root,key,n,hasgraph,rev):
    setup(root,key,n,hasgraph)
    d=root/'editions'/key
    revision(d,rev)
    put(d/'comparison/edition.json',dict(edition='r',revision=rev,added=[n+'1'],shown=[key],additions=1))
    put(d/'views/VIEWS.json',dict(developments=['Pan']))
    (d/'views/landscape.md').write_text(key)
    put(d/'views/developments/Pan.groups.json',dict(Sample=key))
    (d/'views/developments/Pan.md').write_text(key)
    put(d/'leads/leads.json',dict(leads=[dict(kind='family',score=1,key=key,text=key,names=[n+'1'],files=['CascadeMemory/Pan/Basic.lean'])]))
    put(d/'index/META.json',dict(schema=CO.SCHEMA,source=dict(revision=rev),files=[]))
@contextmanager
def fixture_root():
    with tempfile.TemporaryDirectory(dir=D) as tmp:
        root=Path(tmp)
        os.environ['CASCADE_CORPUS_DIR']=tmp
        C.REPO_SNAPSHOT=root/'repo'
        LE.ROOT=root/'state/opening-leads'
        CA.LATEST=root/'sweep/latest.json'
        CA.RUNS=root/'sweep/runs'
        put(LE._file('fixture','architect-1'),dict(first=True,independent=False,scope=[],named=True,told=[]))
        add(root,'old',Y,True,PIN)
        add(root,'new',Z,False,OTHER)
        publish(root,'old')
        release(root,'miss')
        token=ED.PIN.set(None)
        try:yield root
        finally:ED.PIN.reset(token)
def names(t):
    return [r['name'] for r in t['used_by']]
async def read(route):
    if route=='trace':return await A.trace_dependencies(x,'used_by')
    if route=='inspect':return (await A.inspect_definition(x))['corpus']
    if route=='words':return await asyncio.to_thread(W.search,'yarrow zebra')
    if route=='landscape':return await asyncio.to_thread(OR.landscape)
    if route=='development':return await asyncio.to_thread(OR.development,'Pan')
    if route=='group':return await asyncio.to_thread(OR.development,'Pan',group='Sample')
    if route=='changes':return await asyncio.to_thread(ID.changes)
    if route in ('leads','scope'):return await asyncio.to_thread(LE.give,'fixture','architect-1',[Z+'1'] if route=='scope' else [],'family')
    if route=='ask':return await CO.ask('coverage',[])
    raise ValueError(route)
def stamp(r):return r.get('from',r.get('population'))
def body(route,r):
    if route=='trace':return names(r)
    if route=='inspect':return r['used_in_proofs_of']
    if route=='words':return [v['name'] for v in r['results']]
    if route=='landscape':return r['landscape']
    if route in ('development','group'):return r['view']
    if route=='changes':return (r['prospective']['revision'],r['changed_in_the_adopted_release'],[v['name'] for v in r['changes']])
    if route in ('leads','scope'):return (r['family'],r.get('not_in_the_corpus'))
    if route=='ask':return r['read_from']
# Fake the index worker's transport. Read the exact selected local META.json, never launch it.
async def fake_exec(*args,**kw):
    ix=Path(args[args.index('--index')+1])
    async def communicate():
        value=json.loads((ix/'META.json').read_text())
        return json.dumps({'read_from':value['source']['revision']}).encode(),b''
    return NS(communicate=communicate)
CO.asyncio=NS(create_subprocess_exec=fake_exec,wait_for=asyncio.wait_for,subprocess=NS(PIPE=None),TimeoutError=asyncio.TimeoutError)
def short(route,r):
    s=stamp(r)
    return {'edition':s['edition'],'rev':s['revision'][:4],'current':s['current'],'data':body(route,r)}
async def rotations():
    global arm
    evidence={}
    for route,file in [('trace','facts/facts.jsonl'),('inspect','facts/facts.jsonl'),('words','facts/facts.jsonl'),
                ('landscape','views/landscape.md'),('development','views/developments/Pan.md'),('group','views/developments/Pan.groups.json'),
                ('changes','facts/facts.jsonl'),('changes','comparison/edition.json'),('leads','leads/leads.json'),
                ('scope','facts/facts.jsonl'),('ask','index/META.json')]:
        with fixture_root() as root:
            arm=(root/'editions/old'/file,lambda:publish(root,'new'))
            during=await read(route)
            assert arm is None and ED.key()=='new',(route,file)
            after=await read(route)
            publish(root,'old')
            before=await read(route)
            assert body(route,before)!=body(route,after)
            def pair(v):return (stamp(v)['edition'],stamp(v)['revision'],body(route,v))
            ok=pair(during) in (pair(before),pair(after))
            evidence[route+' '+file]=dict(coherent=ok,before=before,during=during,after=after)
            print(route,file,'PASS' if ok else 'MIXED',short(route,during), 'next',short(route,after) if not ok else '-')
    (D/'logs/rotations.json').write_text(json.dumps(evidence,indent=1))
async def renaming():
    # Same edition, head changed to equivalent corpus on another ancestry. Only EDITION.json is replaced.
    with fixture_root() as root:
        routes=('inspect','trace','words','landscape')
        before={r:await read(r) for r in routes}
        assert all(stamp(a)['revision']==PIN for a in before.values())
        revision(root/'editions/old',OTHER)
        assert ED.stamp()['revision']==OTHER
        after={r:await read(r) for r in routes}
        assert all(body(r,before[r])==body(r,after[r]) for r in routes)
        again={r:await read(r) for r in routes}
        F._CACHE.clear()
        fresh={r:await read(r) for r in routes}
        assert all(stamp(a)['revision']==OTHER for a in fresh.values())
        stale=[r for r in routes if stamp(after[r])['revision']!=OTHER and stamp(again[r])['revision']!=OTHER]
        print('same-key revision replacement: warm stale',stale,'cold stale none')
        (D/'logs/rename.json').write_text(json.dumps(dict(before=before,after=after,again=again,fresh=fresh),indent=1))
if __name__=='__main__':
    asyncio.run(rotations())
    asyncio.run(renaming())
