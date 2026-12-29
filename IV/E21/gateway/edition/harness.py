"""Offline fixture adapter. Run with python3 -I -B (or -B) as described in REPORT.md."""
from __future__ import annotations
import ast, asyncio, contextvars, hashlib, importlib, inspect, json, os, pathlib, subprocess, sys, tempfile, time
from pathlib import Path
from types import SimpleNamespace as NS, ModuleType
from contextlib import contextmanager
from collections import Counter

HERE = Path(__file__).resolve().parent
FIXED = os.environ.get("E21_REMEDY") == "1"
OUT = HERE / ("remedy" if FIXED else "baseline")
S = (OUT if FIXED else HERE) / "CascadeServer"
SRC = S / "gateway/cascade_gateway"
PREV = HERE / "fixtures"
os.chdir(HERE)
os.environ['TMPDIR'] = tempfile.tempdir = str(HERE)
assert __debug__ and sys.dont_write_bytecode
pending = None
def audit(event, args):
    global pending
    if event in ("socket.connect","socket.bind","socket.getaddrinfo","subprocess.Popen","os.system","os.posix_spawn"):
        raise AssertionError(event)
    if event == "open":
        p, mode, flags = args
        if isinstance(p, (str,bytes)) and flags & (os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC):
            assert Path(os.fsdecode(p)).resolve().is_relative_to(HERE), p
        if pending and str(p) == str(pending[0]):
            _, fire = pending
            pending = None
            fire()
sys.addaudithook(audit)

def arm(path, fn):
    global pending
    assert not pending
    pending = (path,fn)
def fired():
    assert pending is None, pending
def select(path, names, **inputs):
    """Only selected functions/classes, original body and line numbers, without registration decorators."""
    mod = ModuleType(path.stem)
    mod.__dict__.update(inputs)
    tree = ast.parse(path.read_bytes())
    tree.body = [n for n in tree.body if getattr(n,"name",None) in names]
    assert set(names)=={n.name for n in tree.body}
    for n in tree.body: n.decorator_list = []
    exec(compile(tree,str(path),"exec"),mod.__dict__)
    return mod

sys.path.insert(0,str(S/"gateway"))
import cascade_gateway as pkg
C = select(SRC/"core.py", ["GatewayError","NotFound","atomic_json"], _ToolBase=Exception, os=os,json=json,
           uuid=importlib.import_module('uuid'), ROOT=HERE,STATE=HERE/"state", REPO_SNAPSHOT=HERE/"fixture-repo",
           CALL=contextvars.ContextVar('call'),CALL_PARTICIPANT=contextvars.ContextVar('participant'))
C.Ticket = NS
C.require=lambda *_:None
C.versions=lambda:{"cascade":{"active_release":"r","releases":{"r":{"source":"s"}}}}
C.foundation_identity=lambda name:dict(status='verified-build',build_id='B',release='r')
C.ordinary_build_name=lambda release:"B"
C.foundations_summary=lambda:{}
async def no_op(*args,**kw): pass
async def bank(*args, **kw): return 200, {"open":[]}
C.bank_request=bank
R=NS(is_phase_c=lambda cid:cid in PINS, canonical=lambda cid:cid,
     _registry=lambda:{c:"corpus:"+r for c,r in PINS.items()},Unrouted=C.GatewayError)
PINS={"CT-01":"1"*40,"CT-02":"2"*40,"CT-03":"3"*40}
for name,mod in {"core":C,"research":R,**{k:ModuleType(k) for k in
               ("population","shapes","structure","sweep","executions")}}.items():
    setattr(pkg,name,mod)
    sys.modules['cascade_gateway.'+name]=mod
from cascade_gateway import (checks as checks, edition as ED, trials as TR, facts as F, orientation as OR,
    inspect as I, candidates as CA, questions as Q, identity as ID, leads as LE,
    words as W, consolidation as CO, open_premises as OP)
assert all(Path(m.__file__).parent == SRC for m in (checks,ED,TR,F,OR,I,CA,Q,ID,LE,W,CO,OP))
# Only the index transport is substituted. Use precisely the path the real CO.ask selected.
async def local_index(*args,**kw):
    ix=Path(args[args.index("--index")+1])
    async def communicate():
        value=json.loads((ix/"META.json").read_text())
        return json.dumps({"read_from":value["source"]["revision"]}).encode(),b""
    return NS(communicate=communicate)
CO.asyncio=NS(create_subprocess_exec=local_index,wait_for=asyncio.wait_for,
              subprocess=NS(PIPE=None),TimeoutError=asyncio.TimeoutError)
# Stub out SDK and usage/review/permission services only. Count calls and verify the real gate bound a pair.
counts=Counter()
def check_bound(args):
    assert ED.SNAP.get() is not None
    assert ED.PIN.get()==PINS.get(args.get("commission"))
    assert ED.served() is ED.SNAP.get()[0]
    assert ED.served() is ED.served()
    counts['pinned' if ED.PIN.get() else 'ordinary']+=1
async def after_gate(tool,args):
    check_bound(args)
    await asyncio.sleep(0)
def record(transport,*args):
    assert ED.SNAP.get() is None
    counts[transport]+=1
class LocalSDK:
    _tool_manager=NS(get_tool=lambda name:NS(parameters={"properties":inspect.signature(getattr(A,name)).parameters}))
    async def call_tool(self,name,arguments,context):
        fn=getattr(A,name)
        params=inspect.signature(fn).parameters
        v=fn(**{k:x for k,x in arguments.items() if k in params})
        if inspect.isawaitable(v): v=await v
        return NS(structured_content=v, is_error=False, content=[])
tools="inspect_definition trace_dependencies search_theorems existing get_active_foundation landscape development opening_leads".split()
A=select(SRC/'app.py',tools+['_corpus_trace','_unknown','RecordedMCP','_set_call','_with_leads','rest'],
    asyncio=asyncio, time=time, json=json, pyinspect=inspect, C=C, I=I, OR=OR, FA=F, TR=TR, ED=ED,
    CA=CA, OP=OP, ID=ID, W=W, LE=LE, CO=CO, R=R, NP=NS(parse=lambda pop:(None,None)),
    PR=NS(gate=no_op), RV=NS(gate=after_gate,of=no_op,DURING_READING=set()), U=NS(record=record),
    me=lambda:NS(name="fixture"), PRINCIPAL=contextvars.ContextVar('p',default=NS(name="fixture")),
    ATTRIBUTION_ONLY=("commission","participant_id"),MCPServer=LocalSDK,JSONResponse=lambda d,*args:d)
A.REST={n:(getattr(A,n),True) for n in tools if n!="get_active_foundation"}
sdk=A.RecordedMCP()
async def call(name, args, transport="mcp"):
    assert ED.SNAP.get() is None
    try:
        if transport=="mcp":
            return (await sdk.call_tool(name,args)).structured_content
        assert transport=="rest" and name in A.REST
        async def get_json(): return args
        v=await A.rest(NS(path_params={"op":name},method="POST",json=get_json))
        if not v['ok']: raise AssertionError(v)
        return v["result"]
    finally:
        assert ED.SNAP.get() is None
# Graph writer only from the old fixture. Gateway modules above are loaded exclusively from the new local tree.
sys.modules['tree']=NS()
sys.path.insert(0,str(PREV/"candidate"))
import graph
fixture=select(S/"tests/orientation_test.py",["row","publish_graph"],hashlib=hashlib,G=graph)
x,y,z="Cascade.Pan.X","Cascade.Pan.Y","Cascade.Pan.Z"
Y,Z="Cascade.Pan.Yarrow","Cascade.Pan.Zebra"
PIN,OTHER,THIRD=PINS.values()
async def inspect_call(name):return await call("inspect_definition",dict(name=name),sw.transport)
async def trace_call(name,direction,**kw):return await call("trace_dependencies",dict(name=name,direction=direction,**kw),sw.transport)
sw=select(PREV/'switch.py',['setup','release','publish','case','audit'],ED=ED,F=F,C=C,I=I,fixture=fixture,x=x,y=y,z=z,
          A=NS(inspect_definition=inspect_call,trace_dependencies=trace_call),is_old=False,arm=None,HERE=HERE,
          tempfile=tempfile,Path=Path,os=os,json=json,hashlib=hashlib,transport='mcp')
sys.addaudithook(sw.audit)
publish=sw.publish
e=select(PREV/'extra.py',['add','revision','put','bind','body','names','stamp','fixture_root'],
         D=HERE,C=C,ED=ED,LE=LE,CA=CA,CO=CO,setup=sw.setup,release=sw.release,publish=publish,Y=Y,Z=Z,PIN=PIN,OTHER=OTHER,
         Path=Path,os=os,json=json,tempfile=tempfile,contextmanager=contextmanager)
e.fixture_root=contextmanager(e.fixture_root)
put=e.put
def ancestry(*args):
    assert args==("merge-base","--is-ancestor",PIN,OTHER)
    raise subprocess.CalledProcessError(1,"simulated different ancestry")
refresh=select(S/'sbin/cascade-corpus-refresh',['read','write','name_revision'],pathlib=pathlib,
               json=json,os=os,subprocess=subprocess,git=ancestry)
def rename(root):
    refresh.CORPUS=root
    refresh.write(root/'wanted.json',dict(key="old",source_revision=OTHER,foundation_build="B"))
    refresh.name_revision("old",OTHER)
    assert refresh.read(root/'editions/old/EDITION.json')['revision']==OTHER
def log(name, data):
    (OUT/(name+'.json')).write_text(json.dumps(data,indent=1,sort_keys=True)+'\n')

async def switches():
    """Original 54 schedules unchanged, except that each read is dispatched with the actual gate."""
    out=[]
    for transport in ('mcp','rest'):
        sw.transport=transport
        for window in ("release","load"):
            for route in ("miss","index","probe","uses","inspect"):
                for graph_ok in (True,False):
                    for transitive in ([False] if route=="inspect" else [False,True]):
                        for warm in ([False,True] if window=="release" else [False]):
                            r=await sw.case(window,route,graph_ok,transitive,warm)
                            assert r["body"]==r["label"]=="old" and r["coherent"],r
                            assert r["current"]==(window=="release") and r["after"]["from"]["current"],r
                            out.append(dict(transport=transport,**r))
    log("switches",out)
    print("switches",len(out),Counter((v["transport"],v["window"]) for v in out))
if __name__=="__main__":
    asyncio.run(switches())
    print(counts)
