"""A disposable chain from a synthetic case to a consumer. Every store is made for this run and removed after it."""
import copy, hashlib, importlib.util, json, os, random, shutil, subprocess, sys
from pathlib import Path
REPO=Path(__file__).resolve().parents[1]; sys.path.insert(0,str(REPO/'CascadeServer/tests')); sys.path.insert(0,str(REPO/'CascadeLab'))
import synthetic_lab as L
from synthetic_lab import A,C,F,N,call,ok,root
from cascadelab import trial as T
from cascadelab.bank import applications as AP
NS='Cascade.Inquiry.WarrantedDates.'; MAIN,DEF=NS+'warranted_anti',NS+'warranted'
LEAN=Path(os.environ['TRACE'])/'lean'; OUT={}
state=lambda s:{r['name']:r for r in map(json.loads,open(LEAN/s/'facts/facts.jsonl'))}
class Facts:
    def __init__(s,rows): s.rows=rows
    get=lambda s,n:s.rows.get(n)
    stated_with=lambda s,n:[x for x in (s.rows.get(n) or {}).get('refs',{}).get('statement',()) if x in s.rows]
    closures=property(lambda s:{r['digests']['closure']:[r['name']] for r in s.rows.values()})
def serve(s):
    rows=state(s); F.load=lambda *a:(Facts(rows),None); shutil.copy(LEAN/s/'resolver.json',root/'r.tmp'); os.replace(root/'r.tmp',root/'resolver.json')
rid=lambda:f'chain-{next(N):05d}'
sha=lambda b:hashlib.sha256(b if isinstance(b,bytes) else b.encode()).hexdigest()
CASE={"original":"SYNTHETIC. A sealed gauge read low on Tuesday. Three explanations fit the record: a leaking seal, a cold room, or a drifting spring. The leak would leave the gauge usable on days 1 to 4, the cold room on days 2 to 6, and the drift on days 3 to 9. On Friday the laboratory ruled out the cold room and added no new explanation. On which days may the gauge be used?","domains":["metrology"],"source_ref":"none (constructed)"}
QUOTE="On Friday the laboratory ruled out the cold room and added no new explanation."
INIT=[["cold",[2,6]],["drift",[3,9]],["leak",[1,4]]]
FILES={
'reference.py':'''"""Days on which every remaining explanation leaves the gauge usable, computed from the explanations each time."""
DAYS = range(0, 13)

def make(initial, limits):
    return {n: frozenset(range(a, b + 1)) for n, (a, b) in initial}

def apply(state, op):
    return {n: v for n, v in state.items() if n != op[1]}

def observe(state, query):
    return {"kind": "determination", "value": [t for t in DAYS if all(t in v for v in state.values())]}
''',
'alternatives/failing-counts/shared/span.py':'''def inside(span, t):
    return span[0] <= t <= span[1]
''',
'alternatives/failing-counts/v1.py':'''"""Per day, how many explanations fail on it. Ruling one out lowers the counts of the days it fails on."""
import importlib.util
from pathlib import Path
_s = importlib.util.spec_from_file_location("span", Path(__file__).resolve().parent / "shared/span.py")
span = importlib.util.module_from_spec(_s); _s.loader.exec_module(span)
DAYS = range(0, 13)

def make(initial, limits):
    left = {n: s for n, s in initial}
    return left, {t: sum(not span.inside(s, t) for s in left.values()) for t in DAYS}

def apply(state, op):
    left, failing = state
    s = left.pop(op[1], None)
    for t in DAYS if s else ():
        failing[t] -= not span.inside(s, t)
    return left, failing

def observe(state, query):
    return {"kind": "determination", "value": [t for t, n in state[1].items() if n == 0]}
''',
'alternatives/keep-first/v1.py':'''"""Keeps the first answer: what was warranted stays warranted, but a day gained by learning is missed."""
def make(initial, limits):
    return [t for t in range(0, 13) if all(a <= t <= b for _, (a, b) in initial)]

def apply(state, op):
    return state

def observe(state, query):
    return {"kind": "determination", "value": state}
''',
'grounds/Counts.lean':'''import CascadeMemory.Inquiry.WarrantedDates.Warranted
open Cascade.Inquiry.WarrantedDates
/-- A day on which no explanation fails is a warranted day. -/
theorem Trial.none_fails {H T : Type*} (S : Finset H) (C : H → T → Prop) [∀ h t, Decidable (C h t)] (t : T) :
    (S.filter fun h => ¬ C h t).card = 0 ↔ t ∈ warranted (S : Set H) C := by
  simp [warranted, Finset.filter_eq_empty_iff]
/-- Ruling one out keeps every warranted day. -/
theorem Trial.stays {H T : Type*} [DecidableEq H] (S : Finset H) (h : H) (C : H → T → Prop) :
    warranted (S : Set H) C ⊆ warranted (S.erase h : Set H) C :=
  warranted_anti (by exact_mod_cast S.erase_subset h) C
#print axioms Trial.none_fails
#print axioms Trial.stays
'''}
def workloads():
    r=random.Random(20261226); out={'case':{"initial":INIT,"ops":[["ruled_out","cold"]]}}
    for k in range(12):
        ini=[[f'e{i}',sorted((r.randrange(13),r.randrange(13)))] for i in range(r.randrange(1,6))]
        out[f'random-{k:02d}']={"initial":ini,"ops":[["ruled_out",f'e{r.randrange(6)}'] for _ in range(r.randrange(1,5))]}
    return out
TR='Research/Trials/usable-days'
def trial(src):
    d=src/TR; w=workloads()
    for n,t in {**FILES,**{f'workloads/{k}.json':json.dumps({"schema":T.WORKLOAD_SCHEMA,**v}) for k,v in w.items()}}.items():
        (d/n).parent.mkdir(parents=True,exist_ok=True); (d/n).write_text(t)
    demand={"statement":"After ruling explanations out one at a time, answer the days on which every remaining explanation leaves the gauge usable.","lawful_inputs":"any finite family of day spans; any sequence of names, held or not","reads":"the family once; then each name alone","operations":["ruled_out"],"continuations":"answerable after every request","query":"days","success":{"by":"equal"}}
    (d/'TRIAL.json').write_text(json.dumps({"schema":T.SCHEMA,"capability":"usable-days","title":"Keep the warranted days while explanations are ruled out","demands":{"days":demand},"reference":{"file":"reference.py","note":"recomputes from the explanations"},
     "alternatives":{"failing-counts":{"versions":{"1":{"file":"alternatives/failing-counts/v1.py","demand":"days"}}},"keep-first":{"versions":{"1":{"file":"alternatives/keep-first/v1.py","demand":"days"}}}},
     "workloads":[f'workloads/{k}.json' for k in w],"regressions":[],"grounds":[{"id":"counts","file":"grounds/Counts.lean","declarations":["Trial.none_fails","Trial.stays"],"assumptions":[],"supports":["failing-counts@1"],"recorded":{"sha256":sha(FILES['grounds/Counts.lean']),"build":T._build_id()}}]},indent=1))
    return d
def lean(s):
    lp=os.environ['CHAIN_LEAN_PATH']; g=root/'Counts.lean'; g.write_text(FILES['grounds/Counts.lean'])
    p=subprocess.run(['lean',str(g)],env=dict(os.environ,LEAN_PATH=f'{LEAN/s/"olean"}:{lp}'),capture_output=True,text=True); return {"exit":p.returncode,"said":(p.stdout+p.stderr).replace(str(root),'')[:900]}

async def main():
    L.origin(); src=root/'origin'
    g=lambda *a:subprocess.run(['git','-C',str(src),'-c','user.name=F','-c','user.email=f@example.invalid',*a],check=True,capture_output=True,text=True).stdout.strip()
    def land(m):
        g('add','-A'); g('commit','-qm',m); subprocess.run(['git',f'--git-dir={C.MIRROR}','fetch','-q',str(src),'main:main'],check=True); return g('rev-parse','HEAD')
    async def do(tool,**a):
        done,r=await call(tool,a,rest=True); assert done,(tool,r); return json.loads(r)['result']
    serve('now')
    for c in ('B9-A01','B9-A02'): await do('commission_open',commission=c,text='# Synthetic')
    me={'commission':'B9-A01','participant_id':'lead'}; them={'commission':'B9-A02','participant_id':'lead'}
    # ---- the trial, run and landed
    os.environ['CASCADELAB_REPO']=str(src); d=trial(src); ran=T.run(str(d))
    verdicts={}
    for x in ran['runs']: verdicts.setdefault(x['alternative'],[]).append(x['verdict'])
    ok(set(verdicts['failing-counts@1'])=={'pass'} and len(verdicts['failing-counts@1'])==13,'13 workloads: the realization agrees with the independent reference at every checkpoint',verdicts)
    ok('fail' in verdicts['keep-first@1'],'the same workloads refute a rival, so they can tell',verdicts)
    OUT['rival']={v:verdicts['keep-first@1'].count(v) for v in set(verdicts['keep-first@1'])}
    head=land('trial'); run=next(p for p,r in T.runs_of(d) if r['alternative']=='failing-counts' and r['workload'].endswith('case.json')); runrel=run.relative_to(src).as_posix()
    rec=json.loads(run.read_text()); OUT['case answer']=[c['got']['value'] for c in rec['checkpoints']]
    # ---- the case, kept and read; then the application
    made=await do('bank_add',**me,case=CASE,request_id=rid()); cid=made.get('case_id') or made.get('id'); OUT['case']=cid
    for w in (me,them): await do('bank_open',**w,case_id=cid,reason='examination',request_id=rid())
    d1=rid(); drawn=await do('bank_draw',**me,families=1,request_id=d1)
    held=next(c for c in json.loads(next(p for p in (root/'bank/wd').rglob('*.json') if '"cases"' in p.read_text()[:4000]).read_text())['cases'] if c['family'] in drawn['provenance']['families'])
    app=lambda ev,**k:{**me,'case_id':cid,'request_id':rid(),'declarations':[{'declaration':MAIN,'premises':[{'premise':"hH : H' ⊆ H",'evidence':QUOTE},{'premise':MAIN,'evidence':ev}]},{'declaration':DEF}],**k}
    done,r=await call('bank_apply',dict(app(runrel),case_id=held['id'],declarations=[{'declaration':MAIN,'premises':[]}]),rest=True)
    ok(not done and ('open' in r or 'read' in r),'an application on a case held in an open draw is refused',r); OUT['open draw']=r[:300]
    await do('bank_close',**me,batch=d1,outcome='completed')
    # a reference that is nothing
    for what,ev in (('a run that does not exist',TR+'/runs/20260101T000000000000Z__failing-counts@1__case.json'),('a commit that does not exist','0'*40),('a remark','the trial passed')):
        done,r=await call('bank_apply',app(ev),rest=True); ok(not done,f'refused as evidence: {what}',r); OUT.setdefault('refused',{})[what]=r[:200]
    a=await do('bank_apply',**app(runrel,concludes=True,evidence=['no-such-draw',d1])); aid=a['application_id']
    ok(a['conclusion_standing']['standing']=='provisional' and [x['request_id'] for x in a['conclusion_standing']['evidence_not_counted']]==['no-such-draw'],'a draw that does not exist is not counted, and the conclusion is provisional',a); OUT['conclusion']=a['conclusion_standing']
    async def read(): return next(x for x in (await do('bank_applications',**them,case_id=cid))['applications'] if x['application_id']==aid)
    rows=await read(); OUT['application']=rows
    ok([x['standing'] for x in rows['declarations']]==['current','current'],'both declarations resolve, by digest, to what is served',rows)
    # ---- blind exclusion
    fam=made.get('family') or rows['family']; seen=[]
    for who in (me,them):
        while True:
            b=rid(); done,x=await call('bank_draw',{**who,'families':12,'claim_record':MAIN,'request_id':b},rest=True)
            if not done: OUT.setdefault('draws end',[]).append(x[:200]); break
            seen+=json.loads(x)['result']['provenance']['families']; await do('bank_close',**who,batch=b,outcome='completed')
    ok(fam not in seen,"the case's family is left out of draws for the declaration, in this commission and another",(fam,seen)); OUT['drawn families without it']=len(set(seen))
    # ---- the consumer
    tree=lambda:sha(''.join(sorted(f'{p.relative_to(d)} {sha(p.read_bytes())}\n' for p in d.rglob('*') if p.is_file() and 'runs' not in p.parts and '__pycache__' not in p.parts)))
    pinned={'application':aid,'commit':head,'run':runrel,'run_sha256':sha(run.read_bytes()),'implementation':tree(),'ground':sha((d/'grounds/Counts.lean').read_bytes())}; OUT['pinned']=pinned
    async def consume():
        r=await read(); why=[f"{x['declaration'].split('@')[0].split('.')[-1]}: {x['standing']}" for x in r['declarations'] if x['standing']!='current']
        if r.get('not_in_present_form'): why.append(f"{r['not_in_present_form']} text(s) of the application name nothing now")
        ev=[p.get('evidence') for x in r['declarations'] for p in x['premises']]
        if pinned['run'] not in ev: why.append('the application does not name the run')
        now=[x for x in T.status(str(d))['status'] if x['alternative']=='failing-counts@1']; bench=sorted({x['verdict'] for x in now})
        if bench!=['pass']: why.append(f"bench status: {bench}, changed {sorted({c for x in now for c in x.get('changed',[])})}")
        checks={'application':[x['standing'].split(':')[0] for x in r['declarations']],'evidence named':pinned['run'] in ev,'bench status':bench,'bench replay':(lambda z:z[0].get('same_outcomes',z[0].get('why','')[:60]))(T.replay(str(run))) if run.exists() else 'no run','ground state':T.grounds(str(d))['grounds'][0]['state'],'pinned tree':tree()==pinned['implementation']}
        if not checks['pinned tree']: why.append('the implementation is not the one pinned')
        ans=T.run_one(d,T.load(str(d))[1],'failing-counts','1',T.load(str(d))[1]['alternatives']['failing-counts']['versions']['1'],'workloads/case.json',save_run=False)
        return {'uses it':not why,'why not':why,'checks':checks,'would have answered':ans['checkpoints'][-1]['got'].get('value')}
    x=await consume(); ok(x['uses it'] and x['would have answered']==[3,4],'the consumer resolves every link and answers days 3 and 4',x); OUT['consumer']=x
    # ---- challenges, one at a time
    for s in ('changed','gone'):
        serve(s); x=await consume(); OUT['declaration '+s]=dict(x,ground=lean(s)); ok(not x['uses it'],f'declaration {s}: the consumer refuses',x)
        ok(x['checks']['bench status']==['pass'] and x['checks']['ground state']=='current',f'declaration {s}: the Bench alone still says pass and current',x)
    serve('now'); OUT['ground']=lean('now'); ok(OUT['ground']['exit']==0,'the ground elaborates against the real declaration',OUT['ground'])
    h=d/'alternatives/failing-counts/shared/span.py'; keep=h.read_text(); h.write_text(keep.replace('<= span[1]','< span[1]')); land('a changed dependency')
    x=await consume(); OUT['dependency changed']=x
    ok(not x['uses it'] and x['checks']['bench status']==['pass'] and x['checks']['application']==['current','current'],'a changed dependency: Bench status and the application both still stand; replay and the pinned tree catch it',x)
    h.write_text(keep); v=d/'alternatives/failing-counts/v1.py'; kv=v.read_text(); v.write_text(kv.replace('n == 0','n <= 0')); x=await consume(); OUT['version file changed']=x; ok(x['checks']['bench status']==['stale'],'a changed version file: the Bench calls it stale',x); v.write_text(kv)
    raw=run.read_text(); run.unlink(); land('the run is taken away'); x=await consume(); OUT['run removed']=x; ok(not x['checks']['evidence named'],'a run taken off main: the application no longer names it',x)
    run.write_text(raw); land('back'); x=await consume(); ok(x['uses it'],'all restored: the consumer uses it again',x)
    # ---- what still gets through
    bad=next(p for p,r in T.runs_of(d) if r['alternative']=='keep-first' and r['verdict']=='fail').relative_to(src).as_posix()
    for what,ev in (('a run that FAILED, of another realization',bad),('a file that has nothing to do with it','ci/tree.json'),("the case's own words about something else",'A sealed gauge read low on Tuesday.')):
        done,r=await call('bank_apply',app(ev),rest=True); OUT.setdefault('accepted as supplying a premise',{})[what]=done and json.loads(r)['result']['supplied']
    serve('now'); refs=[x['declaration'] for x in rows['declarations']]
    try: z=AP.record(root/'bank/wd',cid,[{'declaration':refs[0],'premises':[{'premise':'hH','evidence':'runs/none.json'}]}],'lead','B9-A01',request_id=rid()); OUT['the Laboratory below the gateway']={'supplied':z['supplied'],'evidence':'runs/none.json, which does not exist'}
    except BaseException as e: OUT['the Laboratory below the gateway']=repr(e)[:300]
    (Path(os.environ['TRACE'])/'evidence.json').write_text(json.dumps(OUT,indent=1,ensure_ascii=False))
L.run(main)
