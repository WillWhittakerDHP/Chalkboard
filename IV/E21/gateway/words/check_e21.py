"""Run with python3 -ISB check_e21.py in independent-words. No checkout writes or live endpoints."""
import ast
import asyncio
import contextvars
import hashlib
import importlib
import inspect as pyinspect
import json
import os
import sys
import tempfile
import threading
import time
from contextlib import contextmanager
from pathlib import Path
from types import ModuleType, SimpleNamespace as NS

ROOT = Path(__file__).resolve().parent
assert ROOT == Path.cwd()
assert __debug__ and sys.dont_write_bytecode
SRC = ROOT / 'gateway'
os.environ['TMPDIR'] = str(ROOT)

def guard(event, args):
    if event.startswith(('subprocess.', 'os.exec', 'os.spawn', 'os.posix_spawn', 'socket.get')) or event in (
            'os.system', 'socket.connect', 'socket.bind', 'socket.sendto'):
        raise RuntimeError(event)
    if event == 'open' and args[2] & (os.O_WRONLY | os.O_RDWR | os.O_CREAT | os.O_TRUNC):
        paths = args[:1]
    elif event == 'os.rename':
        paths = args[:2]
    elif event == 'os.symlink':
        paths = args[1:2]
    elif event in ('os.mkdir', 'os.remove', 'os.rmdir', 'os.utime'):
        paths = args[:1]
    else:
        return
    for p in paths:
        if not isinstance(p, int) and not Path(os.fsdecode(p)).absolute().is_relative_to(ROOT):
            raise RuntimeError((event, p))

sys.addaudithook(guard)
temp = tempfile.TemporaryDirectory(dir=ROOT)
home = Path(temp.name)
corpus = home/'corpus'
os.environ['CASCADE_CORPUS_DIR'] = str(corpus)
shared = 'Cascade.Demo.amber'
commission, participant = 'A-123', 'architect-1'
pin = 'CT-01'
word = ('search_theorems', dict(query='amber', match='words'))
brief = ('landscape', {})
extended = ('landscape', dict(detail='extended'))
dev = ('development', dict(name='Demo'))
full = ('development', dict(name='Demo', detail='full'))
group = ('development', dict(name='Demo', group='Group'))

def revision(e):
    return e.lower()*40

def unique(e):
    return 'Cascade.Demo.only'+e

def lean(e):
    return 'CascadeMemory/Demo/Side'+e+'.lean'

def binder(e):
    n = 'ABC'.index(e)+1
    return f'h{e} : {n} = {n}'

def scope(*names, kind='family', cid=commission):
    return ('opening_leads', dict(commission=cid, participant_id=participant, scope=list(names), kind=kind))

def write(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_suffix(path.suffix+'.next')
    tmp.write_text(value if isinstance(value, str) else json.dumps(value))
    tmp.replace(path)

def register(name, **kw):
    m = ModuleType(name)
    m.__dict__.update(kw)
    sys.modules[name] = m
    return m

class Error(Exception):
    status = 400

def require(p, scope):
    assert scope == 'inspect' and p.name == 'local'

bank_log = []
async def bank(method, endpoint, body, timeout):
    assert (method, endpoint, body, timeout) == ('POST', '/open-premises', {}, 10)
    assert ED.SNAP.get()
    bank_log.append(ED.key())
    # Identical bank input across all editions. Use production _named and stated.not_mentioned.
    return 200, {'open': [dict(declarations=[shared], said=[], concludes=True)]}

register('gw', __path__=[str(SRC)])
C = register('gw.core', Principal=NS, ROOT=home, STATE=home/'state', REPO_SNAPSHOT=home/'checkout',
             require=require, atomic_json=write, GatewayError=Error, NotFound=Error, bank_request=bank,
             CALL=contextvars.ContextVar('call'), CALL_PARTICIPANT=contextvars.ContextVar('participant'))
R = register('gw.research', canonical=lambda c:c, is_phase_c=lambda c:c==pin,
             _registry=lambda:{pin:'corpus:'+revision('A')}, Unrouted=Error)
register('gw.executions')
register('gw.sweep')
modules = 'edition trials facts words consolidation open_premises stated orientation leads candidates'.split()
ED, TR, FA, W, CO, OP, ST, OR, LE, CA = [importlib.import_module('gw.'+m) for m in modules]
def hashes():
    return {fn:hashlib.sha256((SRC/fn).read_bytes()).hexdigest() for fn in
            [m+'.py' for m in ['app', 'checks', *modules]]}
initial = hashes()
assert initial == {Path(line.split()[1]).name:line.split()[0] for line in (ROOT/'SHA256SUMS').read_text().splitlines()}

# Use the real REST coroutine and RecordedMCP.call_tool, including their gate and finally blocks.
# Stand-ins for access/review/logging, named-population parsing and the SDK. No server.
tools = ['search_theorems', 'landscape', 'development', 'opening_leads']
gated = contextvars.ContextVar('gated')
PRINCIPAL = contextvars.ContextVar('principal', default=NS(name='local'))
NP = NS(parse=lambda p:(None, None))
Request = object
TextContent = NS
JSONResponse = lambda doc, status=200:doc
async def pre(*args):
    assert ED.SNAP.get() is None
async def post(name, args):
    assert ED.SNAP.get() is not None
    gated.get().append(dict(tool=name, start=ED.key(), pin=ED.PIN.get()))
PR = NS(gate=pre)
RV = NS(gate=post, DURING_READING=())
U = NS(record=lambda *args:None)
class MCPServer:
    _tool_manager = NS(get_tool=lambda name:NS(parameters={'properties':pyinspect.signature(REST[name][0]).parameters}))
    async def call_tool(self, name, args, context):
        return NS(content=[], structured_content=await REST[name][0](**args), is_error=False)

source = SRC/'app.py'
tree = ast.parse(source.read_text())
keep = {*tools, 'rest', 'me', '_set_call', '_with_leads', 'RecordedMCP'}
tree.body = [f for f in tree.body if getattr(f, 'name', None) in keep or
             isinstance(f, ast.Assign) and getattr(f.targets[0], 'id', None)=='ATTRIBUTION_ONLY']
assert len(tree.body) == len(keep)+1
for node in tree.body:
    if getattr(node, 'name', None) in tools:
        node.decorator_list = []
exec(compile(tree, str(source), 'exec'), globals())
REST = {n:(globals()[n], True) for n in tools}
mcp = RecordedMCP()
records = []
async def call(label, request=word, *, transport='rest', refused=False):
    op, args = request
    gate = []
    token = gated.set(gate)
    try:
        if transport=='rest':
            async def body():
                return args.copy()
            r = await rest(NS(method='POST',path_params={'op':op}, json=body))
        else:
            reply = await mcp.call_tool(op,args)
            if 'opening_leads' in reply.structured_content:
                assert [json.loads(c.text) for c in reply.content]==[dict(opening_leads=reply.structured_content['opening_leads'])]
            r = dict(ok=True, result=reply.structured_content)
        assert len(gate)==1 and gate[0]['tool']==op
        assert r['ok'] is not refused, (label,r)
        records.append(dict(label=label, transport=transport, args=args, gate=gate[0], response=r))
        return r.get('result', r.get('error'))
    finally:
        gated.reset(token)
        assert ED.SNAP.get() is None

def index_files(path, e):
    write(path/'META.json', dict(schema=CO.SCHEMA, source=dict(revision=revision(e)), files=['families.000.json']))
    write(path/'families.000.json',
          {'family-'+e:{'class':'definitional_copy','members':[dict(name=n) for n in [shared, unique(e)]]}})

def edition(e):
    return corpus/'editions'/('corpus--'+e)

def make(e):
    d = edition(e)
    write(d/'EDITION.json', dict(schema=ED.SCHEMA, revision=revision(e), built_at='time-'+e,
                                 foundation_build='build-'+e, stages={'facts':dict(code=e,config='fixed')}))
    module = 'CascadeMemory.Demo.Side'+e
    rows = [dict(name=n,kind='theorem',tier='research',module=module,file=lean(e),line=i+1,
                 doc='amber from '+e, sig=f'{n} ({binder(e)}) : True', binders=[['e', True]],
                 refs={'statement':[],'proof':[]}) for i,n in enumerate([shared,unique(e)])]
    data = {'facts.jsonl':''.join(json.dumps(row)+'\n' for row in rows), 'wanted.json':'{}'}
    for k,v in data.items():
        write(d/'facts'/k,v)
    write(d/'facts/FACTS.json', dict(schema=FA.SCHEMA,files={k:hashlib.sha256(v.encode()).hexdigest() for k,v in data.items()}))
    write(d/'views/VIEWS.json',dict(developments=['Demo']))
    write(d/'views/atlas.json',dict(cards=[dict(id=module,c=['Demo development'])]))
    for f in ['landscape.md','landscape-extended.md','developments/Demo.md','developments/Demo.full.md']:
        write(d/'views'/f,f'{f}-{e}')
    write(d/'views/developments/Demo.groups.json',{'Demo.Group':'group-'+e})
    write(d/'leads/leads.json',dict(leads=[dict(kind='family',score=1,key='key-'+e,text='lead-'+e,
                                               names=[unique(e)],files=[lean(e)])]))
    index_files(d/'index',e)
    write(CA.RUNS/(e+'.json'),dict(run=e,inputs=dict(corpus_revision=revision(e),structure=e),candidates=[
         dict(kind='duplicate',members=[dict(name=shared),dict(name=unique(e))],score=1,fingerprint='sweep-'+e)]))

def publish(e):
    (corpus/'next').symlink_to('editions/'+edition(e).name)
    (corpus/'next').replace(corpus/'current')
    write(corpus/'wanted.json',dict(key=edition(e).name,source_revision=revision(e)))

def reset(e='A'):
    ED._CACHE.clear()
    FA._CACHE.clear()
    CO._CACHE.update(key=None,meta=None,names={})
    OP._LAST.clear()
    bank_log.clear()
    publish(e)

def stamp(r):
    return r.get('population',r.get('from'))

def stable(r):
    return {k:v for k,v in r.items() if k not in ('population','from')}

def check(r,e,current=True,*,pinned=False,rev=None):
    s = stamp(r)
    assert (s['edition'],s['revision'],s['foundation_build'],s['generated_at']) == (
        edition(e).name,rev or revision(e),'build-'+e,'time-'+e), s
    assert s['current'] is current and bool(s.get('why')) is not current, s
    assert bool(s.get('pinned')) is pinned
    if not pinned:
        assert s['generator']==ED.generator(dict(stages={'facts':dict(code=e,config='fixed')}))
    if 'results' in r:
        assert r['matched']==r['searched']==2 and r['parts']==['Demo/Side'+e]
        assert {row['name'] for row in r['results']}=={shared,unique(e)}
        assert all(row['file']==lean(e) and row['statement']==f"{row['name']} ({binder(e)}) : True"
                   for row in r['results'])
        assert r['consolidation']['in_a_family']=={n:[f'family-{e} (definitional_copy, not consolidated)']
                                                 for n in (shared,unique(e))},r
        assert r['open_premises']['of']=={shared:[binder(e)]},r
    elif 'view' in r or 'landscape' in r:
        v = r.get('view',r.get('landscape'))
        assert v.splitlines()[0].endswith('-'+e)
        assert (binder(e) in v) is (not v.startswith('group-'))
        assert all(binder(x) not in v for x in 'ABC' if x!=e)
    elif 'family' in r:
        want = r['scope']
        if want=='the whole corpus':
            assert r['family']==['lead-'+e]
        else:
            known = {unique(e),lean(e),'CascadeMemory.Demo.Side'+e, 'Demo', 'Cascade.Demo'}
            assert r.get('not_in_the_corpus',[])==[n for n in want if n not in known], r
            assert r['family']==(['lead-'+e] if known.intersection(want) else []),r

@contextmanager
def after(obj, attr, action, when=lambda args:True):
    original = getattr(obj, attr)
    hits = []
    def instrument(*args,**kwargs):
        value = original(*args,**kwargs)
        if not hits and when(args):
            snap = ED.SNAP.get()
            assert snap is not None
            hits.append((ED.key(),threading.current_thread().name))
            action()
            assert ED.SNAP.get() is snap and ED.key()==hits[0][0]
        return value
    setattr(obj,attr,instrument)
    try:
        yield hits
        assert len(hits)==1, attr
    finally:
        setattr(obj,attr,original)

def label_of(req):
    return req[0]+' '+json.dumps(req[1],sort_keys=True)

rotate = []
async def rotation_tests():
    scopes = [scope(unique('B')),scope(unique('A')),scope(unique('A'),unique('B')),
              scope(lean('A'),lean('B')),scope('CascadeMemory.Demo.SideB'),scope('Demo'),scope('Cascade.Demo')]
    views = [brief,extended,dev,full,group]
    controls = {}
    for e in 'AB':
        reset(e)
        for req in [word,*views,*scopes]:
            r = await call('fixed '+e,req)
            check(r,e)
            controls[e,label_of(req)] = r
        assert bank_log==[edition(e).name]
    async def run(req,obj,attr,*,warm=True,stamp_before=False,when=lambda a:True,transport='rest'):
        for a,b in ('AB','BA'):
            reset(a)
            label = f'{transport} {"warm" if warm else "cold"} {a}->{b} {obj.__name__}.{attr} {label_of(req)}'
            if warm:
                # Prime both indexes and put the other edition in the short-lived premise cache.
                for v in (a,b):
                    publish(v)
                    for q in ([word,req] if req!=word else [word]):
                        assert await call('prime '+label,q,transport=transport)==controls[v,label_of(q)]
                publish(a)
                assert all('_words' in FA._CACHE[str(edition(v)/'facts')].__dict__ for v in (a,b))
                assert OP._LAST['of'] is FA._CACHE[str(edition(b)/'facts')]
            bank_log.clear()
            with after(obj,attr,lambda:publish(b),when) as hits:
                r = await call('rotating '+label,req,transport=transport)
            assert hits[0][0]==edition(a).name
            check(r,a,stamp_before)
            assert stable(r)==stable(controls[a,label_of(req)]),label
            follow = await call('next '+label,req,transport=transport)
            assert follow==controls[b,label_of(req)],label
            if req==word or req in views and req!=group:
                assert bank_log==[edition(a).name,edition(b).name],(label,bank_log)
            rotate.append(dict(test=label,tool=req[0],worker=hits[0][1],edition=stamp(r)['edition'],
                               current=stamp(r)['current'],next=stamp(follow)['edition']))
    for obj,attr,warm,late in [(FA,'_read',False,False),(ED,'bind',True,False),(W.Index,'search',True,False),
                               (W,'search',True,True),(CO,'for_results',True,True),(OP,'_named',True,True)]:
        await run(word,obj,attr,warm=warm,stamp_before=late)
    await run(word,W,'search',stamp_before=True,transport='mcp')
    for req in views:
        await run(req,OR,'_views')
        if req!=group:
            await run(req,OR,req[0],stamp_before=True)
    await run(scopes[0],FA,'_read',warm=False)
    for req in scopes:
        await run(req,LE,'_touches')
    await run(scopes[2],ED,'_read',when=lambda args:args[0].name=='leads.json')
    assert len({row['test'] for row in rotate})==len(rotate)==50
    print('Rotations:',len(rotate), {key:sum(row['tool']==key for row in rotate) for key in tools})

async def cache_tests():
    # Fast-forward only the premise module's clock. Exercise both sides of its actual TTL.
    reset()
    clock = NS(now=1000.)
    OP.time = NS(monotonic=lambda:clock.now)
    try:
        for t,e,q in [(0,'A',word),(1,'A',brief),(2,'A',dev),(3,'B',word),(4,'B',brief),
                      (5,'A',word),(6,'A',word),(7,'B',dev),(8,'B',word),
                      (7+OP.KEPT-0.01,'B',word),(7+OP.KEPT,'B',word)]:
            clock.now=1000+t
            publish(e)
            r = await call(f'cache t={t} {e}',q)
            check(r,e)
            assert OP._LAST['of'] is FA._CACHE[str(edition(e)/'facts')]
        assert bank_log==[edition(e).name for e in 'ABABB'],bank_log
        cache_log = bank_log.copy()
        # The old answer must not mask an unavailable bank on the next edition.
        async def unavailable(*a,**k):
            return 503, {}
        C.bank_request = unavailable
        publish('A')
        try:
            r = await call('cache failed A')
            assert 'open_premises' not in r and stamp(r)['edition']==edition('A').name
            assert OP._LAST['rows'] is None
        finally:
            C.bank_request = bank
        publish('B')
        check(await call('cache after failed A'),'B')
        assert bank_log==cache_log+[edition('B').name]
        # Same facts, hit before and after a rotation during the search.
        with after(W.Index,'search',lambda:publish('A')):
            check(await call('cache hot B -> A'),'B',False)
        assert bank_log==cache_log+[edition('B').name]
        check(await call('cache hot next A'),'A')
        assert bank_log[-1]==edition('A').name
    finally:
        OP.time = time
    print('Cache: fixed/rotated/TTL requests for 11 calls',cache_log, 'KEPT', OP.KEPT)
    return cache_log

async def concurrent():
    # Leave A suspended while B and C complete. C evicts A's facts. The last finisher
    # must cache its own result, and a fresh C request must not reuse that result.
    reset()
    entered, resume = asyncio.Event(), asyncio.Event()
    async def delayed(*a,**kw):
        if ED.key()==edition('A').name:
            entered.set()
            await resume.wait()
        return await bank(*a,**kw)
    C.bank_request = delayed
    try:
        first = asyncio.create_task(call('overlap A suspended in bank'))
        await asyncio.wait_for(entered.wait(),5)
        for e in 'BC':
            publish(e)
            check(await call('overlap '+e),e)
        assert str(edition('A')/'facts') not in FA._CACHE
        resume.set()
        check(await asyncio.wait_for(first,5),'A',True)
        check(await call('overlap next C'),'C')
        assert bank_log==[edition(e).name for e in 'BCAC'],bank_log
    finally:
        C.bank_request = bank
        resume.set()
    # A view needs a second facts lookup for the atlas after its bank await.
    reset()
    entered.clear()
    resume.clear()
    C.bank_request = delayed
    try:
        first = asyncio.create_task(call('overlap development A',dev))
        await asyncio.wait_for(entered.wait(),5)
        for e in 'BC':
            publish(e)
            check(await call('overlap dev '+e,dev),e)
        resume.set()
        check(await asyncio.wait_for(first,5),'A',True)
        check(await call('overlap dev next C',dev),'C')
        assert bank_log==[edition(e).name for e in 'BCAC']
    finally:
        C.bank_request = bank
        resume.set()
    print('Interleaved requests: A paused, B C finished, A resumed, fresh C correct for search and development')

async def snapshots():
    reset('B')
    pinned_word = ('search_theorems',dict(word[1],commission=pin))
    pairs = [(pinned_word,word),(('landscape',dict(commission=pin)),brief),
             (('development',dict(name='Demo',commission=pin)),dev),
             (scope(unique('B'),cid=pin),scope(unique('B')))]
    for fixed,live in pairs:
        check(await call('fixed pin A',fixed),'A',pinned=True)
        check(await call('production after pin B',live),'B')
    mapping = corpus/'pinned.json'
    old = mapping.read_text()
    with after(W.Index,'search',lambda:write(mapping,{})):
        check(await call('pin withdrawn in search',pinned_word),'A',pinned=True)
    assert 'not on the server yet' in await call('missing pin',pinned_word,refused=True)
    with after(ED,'bind',lambda:write(mapping,old)):
        assert 'not on the server yet' in await call('pin appears after absent bind',pinned_word,refused=True)
    check(await call('pin restored',pinned_word),'A',pinned=True)
    check(await call('unpin B'),'B')
    (corpus/'current').rename(corpus/'previous')
    with after(ED,'bind',lambda:publish('A')):
        assert 'no corpus edition is served yet' in await call('current appears after absent bind',refused=True)
    check(await call('next A after absent'),'A')
    # Refresh may name an unchanged edition for a different revision.
    meta = edition('A')/'EDITION.json'
    old = meta.read_text()
    try:
        for req in (word,brief,dev,scope(unique('A'))):
            write(meta,old)
            with after(ED,'bind',lambda:write(meta,dict(json.loads(old),revision=revision('D')))):
                before = await call('same key prior revision',req)
                check(before,'A')
            later = await call('same key later revision',req)
            check(later,'A',rev=revision('D'))
            assert stable(before)==stable(later)
    finally:
        write(meta,old)
    print('Fixed snapshots: live/pin, missing/restored, same-key metadata OK')

async def attached_leads():
    reset()
    who = 'architect-2'
    LE.assign(commission,who,'',[unique('B')],False)
    req = ('search_theorems',dict(word[1],commission=commission,participant_id=who))
    with after(W,'search',lambda:publish('B')):
        r = await call('MCP attached scope A -> B',req,transport='mcp')
    check(r,'A',True)
    leads = r['opening_leads']
    assert stamp(leads)['edition']==edition('A').name and not stamp(leads)['current']
    assert leads['not_in_the_corpus']==[unique('B')] and 'leads' not in leads
    r = await call('MCP attached next B',req,transport='mcp')
    check(r,'B')
    assert 'opening_leads' not in r
    r = await call('MCP explicit scope B',('opening_leads',dict(commission=commission,participant_id=who,kind='family')),transport='mcp')
    check(r,'B')
    print('MCP attached scope and next explicit scope OK')


async def boundaries():
    reset()
    # Latest sweep has its own pointer. Keep its effects separate from family-only scope.
    write(CA.LATEST,dict(run='A'))
    query = scope(shared,kind='equal')
    before = await call('outside snapshot: A sweep A',query)
    assert before['equal']==[f'duplicate: {shared}, {unique("A")}']
    def advance():
        publish('B')
        write(CA.LATEST,dict(run='B',sequence=2))
    with after(ED,'_read',advance,lambda args:args[0].name=='leads.json'):
        mixed = await call('outside snapshot: A leads then B sweep',query)
    assert stamp(mixed)['edition']==edition('A').name and not stamp(mixed)['current']
    assert mixed['equal']==[f'duplicate: {shared}, {unique("B")}']
    publish('A')
    fixed = await call('outside snapshot: A fixed with B latest',query)
    assert stamp(fixed)['current'] and fixed['equal']==mixed['equal']
    pinned = await call('outside snapshot: no sweep on pinned A',scope(shared,kind='equal',cid=pin))
    assert pinned['equal']==[]
    # Also show both sources in one reply (use a new participant so delivery state is empty).
    who='architect-3'
    LE.assign(commission,who,'',None,False)
    combo = await call('outside snapshot: both lead sources',('opening_leads',dict(
        commission=commission,participant_id=who,scope=[unique('A'), shared])))
    assert combo['leads']==['lead-A',mixed['equal'][0]] and stamp(combo)['edition']==edition('A').name
    print('Separate sweep:', stamp(combo)['edition'],combo['leads'])

    reset()
    checkout = C.REPO_SNAPSHOT/CO.DIR
    index_files(checkout,'C')
    check(await call('checkout control intact A'),'A')
    # A's rows have been found but A is pruned before consolidation. Model loss
    # of the edition path with a reversible local rename, no file deletion.
    retired = corpus/'retired'
    def prune():
        publish('B')
        edition('A').rename(retired)
    try:
        with after(W,'search',prune):
            r = await call('outside snapshot: current changes and A pruned',word)
        assert stamp(r)['edition']==edition('A').name
        assert r['open_premises']['of']=={shared:[binder('A')]}
        assert r['consolidation']['in_a_family']=={shared:['family-C (definitional_copy, not consolidated)']}
        check(await call('after pruning B'),'B')
    finally:
        retired.rename(edition('A'))
    # Control: only a missing META on a fixed snapshot also selects the committed fallback.
    reset()
    index = edition('A')/'index'
    try:
        index.rename(retired)
        fixed = await call('outside snapshot: fixed A without edition index')
        assert fixed['consolidation']==r['consolidation']
        pinned = await call('outside snapshot: pinned A without edition index',('search_theorems',dict(word[1],commission=pin)))
        assert 'consolidation' not in pinned and stamp(pinned)['pinned']
        checkout.rename(home/'other-checkout')
        unavailable = await call('outside snapshot: neither index available')
        assert 'consolidation' not in unavailable
    finally:
        retired.rename(index)
    check(await call('index restored A'),'A')
    print('Checkout fallback:', stamp(r)['edition'],r['consolidation']['in_a_family'],r['open_premises']['of'])
    return {'separate_sweep':combo,'pruned_after_search':r,'missing_index_fixed':fixed}

async def provenance_tests():
    """Vary an external basis with the edition held fixed, then switch both pointers."""
    reset()
    who = 'architect-4'
    names = [unique('A'),shared,unique('B')]
    q = scope(*names,kind='equal')
    def latest(run):
        # Include unique lengths to force latest_run's (mtime, size) cache to distinguish writes.
        write(CA.LATEST,dict(run=run,sequence='x'*len(records)))
    def check_stamp(res, key, fresh):
        assert stamp(res)['edition']==edition(key).name and stamp(res)['current'] is fresh
        assert stamp(res)['revision']==revision(key)
    latest('A')
    a = await call('basis: scope A + sweep A',q)
    assert a['not_in_the_corpus']==[unique('B')] and unique('A') in a['equal'][0]
    # Same candidates but change the run, structure and recorded revision. No body or label change?
    new = json.loads((CA.RUNS/'A.json').read_text())
    new.update(run='alternate-run-C',inputs=dict(corpus_revision=revision('C'),structure='alternate-structure-C'))
    write(CA.RUNS/'alternate-run-C.json',new)
    latest('alternate-run-C')
    with after(CA,'latest_run',lambda:None):
        same = await call('basis: scope A + changed run and revision, same candidates',q)
    assert CA._READ_CACHE[CA.RUNS/'alternate-run-C.json'][1]==new
    assert same==a
    latest('B')
    fixed = await call('basis: fixed A + B sweep, explicit unknown B',q)
    check_stamp(fixed,'A',True)
    assert fixed['not_in_the_corpus']==[unique('B')] and unique('B') in fixed['equal'][0]
    assert {k for k in fixed if fixed[k]!=a.get(k)}=={'equal'} and fixed.keys()==a.keys()
    assert set(fixed)=={'from','role','scope','not_in_the_corpus','equal'}
    # Shared name is what selects the candidate. Unknown B alone never selects it.
    only = await call('basis: B-only unknown scope on fixed A',scope(unique('B'),kind='equal'))
    assert only['equal']==[] and only['not_in_the_corpus']==[unique('B')]
    # Direct and auto-attached lead data with default kind are the same.
    LE.assign(commission,who,'',names,False)
    direct = await call('basis: both sources explicit',scope(*names,kind=None))
    req = ('search_theorems',dict(word[1],commission=commission,participant_id=who))
    attached = await call('basis: both sources MCP first search',req,transport='mcp')
    check(attached,'A')
    assert attached['opening_leads']==direct
    assert direct['leads']==['lead-A',fixed['equal'][0]] and direct['not_in_the_corpus']==[unique('B')]
    assert set(direct)=={'from','role','scope','not_in_the_corpus','leads','found','more','note'}
    assert not any(s in json.dumps(direct).lower() for s in ('detached','basis',revision('B'),'corpus--b'))
    for first,second in ('AB','BA'):
        publish(first)
        latest(first)
        def flip():
            publish(second)
            latest(second)
        with after(LE,'_touches',flip):
            r = await call(f'basis: after scope {first}->{second}',q)
        check_stamp(r,first,False)
        assert r['not_in_the_corpus']==[unique(second)] and unique(second) in r['equal'][0]
        follow = await call(f'basis: follow {second}',q)
        check_stamp(follow,second,True)
        assert follow['equal']==r['equal'] and follow['not_in_the_corpus']==[unique(first)]
    # Unchanged word hits and family file, different index root + revision, only META absent from edition.
    reset()
    control = await call('basis: intact A index')
    check(control,'A')
    checkout = C.REPO_SNAPSHOT/CO.DIR
    index_files(checkout,'A')
    meta = checkout/'META.json'
    doc = json.loads(meta.read_text())
    doc['source']['revision']=revision('C')
    write(meta,doc)
    edition_meta = edition('A')/'index/META.json'
    moved = home/'held-meta'
    edition_meta.rename(moved)
    try:
        det = await call('basis: fixed A missing META, same family contents in checkout C')
        assert CO._CACHE['key'][0]==str(checkout) and CO._CACHE['meta']['source']['revision']==revision('C')
        assert det==control
        assert set(det['consolidation'])=={'in_a_family','next'}
    finally:
        moved.rename(edition_meta)
    assert await call('basis: fixed A META restored')==control
    assert CO._CACHE['key'][0]==str(edition('A')/'index')
    print('Detached basis: unmarked. Changing only sweep or checkout provenance kept the complete replies identical.')
    return dict(scope_fixed=fixed,combined=direct,explicit_equals_mcp=True,
                equal_after_run_and_revision_change=same==a,
                equal_after_index_root_and_revision_change=det==control,
                evidence='Full responses in calls.jsonl under basis: labels. B-only scope did not match. Shared name selected a B candidate on A.')


async def main():
    for e in 'ABC':
        make(e)
    for cid in (commission,pin):
        LE.assign(cid,participant,'',None,False)
    write(corpus/'pinned.json',{revision('A'):dict(edition=edition('A').name,state='ok')})
    await rotation_tests()
    cache_log = await cache_tests()
    await concurrent()
    await snapshots()
    await attached_leads()
    limits = await boundaries()
    limits["detached_basis"] = await provenance_tests()
    assert initial==hashes()
    assert all(r['gate'] for r in records)
    summary = dict(supplied_pin="16051c29", source=str(SRC),sha256=initial, gated_calls=len(records),
                   scope="Synthetic on-disk editions. Production trials.gate and dispatch bodies in-process. SDK, access, review, registry, bank and unrelated services stubbed. Commit identity supplied, not independently verified.",
                   passed=["Retained-edition rotations vs fixed controls", "30s cache reuse and expiry with simulated clock", "Overlapping gated calls and eviction", "Fixed pins and missing snapshots", "Same-key revision replacement", "MCP attached scope"],
                   rotation_cases=len(rotate),rotations=rotate, cache_log=cache_log,limits=limits)
    write(ROOT/'results.json',json.dumps(summary,indent=2)+'\n')
    write(ROOT/'calls.jsonl',''.join(json.dumps(r,ensure_ascii=False)+'\n' for r in records))
    print('Verified',len(records),'gated calls; gateway reader hashes unchanged.')

if __name__=='__main__':
    with temp:
        asyncio.run(main())
