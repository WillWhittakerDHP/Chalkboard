"""Independent synthetic receipt and missing-comparison schedules. No worker or real check."""
import asyncio, json, re, time
from types import SimpleNamespace as NS
from harness import (SRC, A, C, R, ED, PIN, OTHER, FIXED, counts, checks, select,
                     call, publish, put, e, log)
from run import world, read, COMP
from cascade_gateway import pointofuse as PU

# Use E21's actual check flow with a fake local job, admission slot and source file metadata.
m=select(SRC/'app.py',['lean_check','op_lean_check','followed'],C=C,ED=ED,PU=PU,R=R,checks=checks,
         asyncio=asyncio,json=json,re=re,me=lambda:NS(connection='local',name='local'),
         glossed_theorems=lambda *a:{})
A.lean_check=m.lean_check
A.REST["lean_check"]=(m.op_lean_check,True)
R.is_commission_number=lambda c:bool(c)
C.incarnation=lambda w:'test'
C.get_ws=lambda w:{}
C._rel_parts=lambda p:p.split('/')
C.file_mark=lambda w,p:('sha','mark')
C.source_files=lambda *a,**kw:{}
C.parse_json_tail=json.loads
C.stamp_currency=lambda w,r:r
C.now=lambda:'fixture'
C.ADMISSION=NS(ticket=lambda *a:NS(state='queued',started_at=None,queued_at=time.time(),id='local'),position=lambda t:None)
checks.LONG_POLL=.05

async def receipt(transport,pinned):
    with world() as root:
        PU.ROOT=root/'notices'
        for key in ['old','new']: put(root/'editions'/key/'reader/TOOL',{})
        e.bind(root,{PIN:'old',OTHER:'new'})
        checks.RUNS=checks.CheckRuns()
        go=asyncio.Event()
        started=[]
        async def simulate(ws,profile,args,ticket):
            key=args[args.index('--corpus')+1]
            assert ED.key()==key
            started.append(key)
            await go.wait()
            await ticket.begin()
            assert ED.key()==key
            row=dict(name='Local.X',file='A.lean',line=1,digest='x',same=[[key+'.Y','Y.lean']])
            report={'ok':True,'corpus':{'edition':key,'entry_points':{'A.lean':{'rows':[row],'changed':['Local.X']}}}}
            return {'selected':key},json.dumps(report),''
        C.run_job=simulate
        args=dict(workspace='fixture',files=['A.lean'],detail='full')
        if pinned: args.update(commission='CT-01')
        async def ask(**kw): return await call('lean_check',{**args,**kw},transport)
        first=await ask()
        assert first['state']=='queued' and first['new_submission']
        publish(root,'new')
        retry=await ask(check_id=first['check_id'])
        assert retry['check_id']==first['check_id'] and not retry['new_submission']
        fresh=await ask()
        assert fresh['new_submission']==(not pinned) and (fresh['check_id']==first['check_id'])==pinned
        assert started==(['old'] if pinned else ['old','new'])
        go.set()
        await asyncio.gather(*(r.task for r in checks.RUNS.runs.values()))
        v=await ask(check_id=first['check_id'])
        assert v['state']=='complete' and v['job']['selected']=='old' and v['corpus']['from']['revision']==PIN and v['corpus']['from']['current'] is pinned,v
        assert 'old.Y' in v['corpus']['leads'][0]
        newer=await ask(check_id=fresh['check_id'])
        assert newer['job']['selected']==('old' if pinned else 'new')
        assert newer['corpus']['from']['revision']==(PIN if pinned else OTHER)
        if transport=='mcp':
            for override in [dict(connected=True),dict(commission='CT-02')]:
                try: await ask(check_id=first['check_id'],**override)
                except C.NotFound: pass
                else: raise AssertionError('different caller or options matched')
        return dict(transport=transport,pinned=pinned,started=started,explicit=v['corpus'],no_id=newer['corpus'])

async def comparison(scenario,pin):
    with world() as root:
        e.bind(root,{PIN:'old'})
        path=root/'editions/old'/COMP
        if scenario=='missing': path.rename(path.with_suffix('.saved'))
        if scenario=='invalid': path.write_text('{')
        if scenario=='wrong-release': put(path,dict(edition='different',revision=PIN,added=[]))
        if scenario=='empty': put(path,dict(edition='r',revision=PIN,added=[],additions=0,shown=['old']))
        if scenario=='legacy': put(path,dict(edition='r',revision=PIN,shown=['old']))
        if scenario=='page': put(path,dict(edition='r',revision=PIN,added=['Cascade.Pan.Yarrow1','Cascade.Pan.Yarrow2'],additions=2,shown=['old']))
        if pin: publish(root,'new')
        opts=dict(changes='Pan',offset=1,limit=1) if scenario=='page' else {}
        v=await read('changes','CT-01' if pin else None,**opts)
        if scenario in ('missing','invalid','wrong-release'):
            assert v['absent'] and v['changes']==[] and 'added' not in v
        else:
            assert v['from']['revision']==PIN and v['changed_in_the_adopted_release']==['old']
            assert v['added']['written']=={'empty':0,'legacy':3,'page':2}[scenario]
            if scenario=='page': assert [r['name'] for r in v['changes']]==['Cascade.Pan.Yarrow2']
        return dict(scenario=scenario,pinned=pin,result=v)
async def main():
    receipts=[await receipt(t,p) for t in ('mcp','rest') for p in [False,True]]
    availability=[await comparison(k,p) for k in ('missing','invalid','wrong-release','empty','legacy','page') for p in [False,True]]
    print('receipt schedules',len(receipts),'comparison controls',len(availability),'gated calls',dict(counts))
    log('controls',dict(receipts=receipts,availability=availability))
if __name__=='__main__':asyncio.run(main())
