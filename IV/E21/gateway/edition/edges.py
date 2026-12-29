"""Targeted checks of changes and the previous post-facts retirement schedule."""
from harness import PIN, OTHER, THIRD, ED, F, e, publish, rename, log
import asyncio

async def changes_examples():
    from run import world, read, check
    examples={}
    with world() as root:
        e.bind(root,{PIN:'old',OTHER:'old'})
        examples['before']=await read('changes')
        examples['shared_pin']=await read('changes','CT-02')
        rename(root)
        examples['warm']=await read('changes')
        F._CACHE.clear()
        ED._CACHE.clear()
        examples['cold']=await read('changes')
        for name,v in examples.items():
            check('changes',v,'old','CT-02' if name=='shared_pin' else None,rev=PIN if name=='before' else OTHER)
            assert v['changes']==examples['before']['changes']
            print(name, 'from', v['from']['revision'][:12], 'current',v['from']['current'],
                  'prospective',v['prospective']['revision'][:12],v['prospective']['label'])
    return examples

async def retirement():
    from run import world, read, check, MINT
    out={}
    for route in ('trace','inspect','words','changes'):
        with world() as root:
            e.add(root,'third',MINT,False,THIRD)
            before=await read(route)
            check(route,before,'old')
            F._CACHE.clear()
            ED._CACHE.clear()
            events=[]
            real=F._read
            def after_load(d):
                got=real(d)
                assert ED.SNAP.get() and d.parent.name=='old' and got[0] and not events
                events.append(d.parent.name)
                publish(root,'new')
                publish(root,'third')
                (root/'editions/old').rename(root/'retired')
                assert ED.key()=='old'
                return got
            F._read=after_load
            try: mid=await read(route)
            finally: F._read=real
            assert events==['old']
            after=await read(route)
            check(route,after,'third')
            assert e.stamp(mid)['revision']==PIN and e.stamp(mid)['edition']=='old' and not e.stamp(mid)['current']
            if route!='changes':
                check(route,mid,'old',current=False)
                assert e.body(route,mid)==e.body(route,before)
            else:
                assert mid['prospective']==before['prospective']
                assert all('Zebra' not in r['name'] and 'Mint' not in r['name'] for r in mid['changes'])
                for name,d in [('before',before),('retired',mid)]:
                    print(name,'prospective.additions',d['prospective']['additions'],'shown',d['changed_in_the_adopted_release'],
                        'rows',[r['name'] for r in d['changes']])
            out[route]=dict(before=before,during=mid,after=after)
    return out

async def run_edges():
    ex=await changes_examples()
    retired=await retirement()
    log('examples',dict(same_key=ex,retirement=retired))
    mismatches=[k for k,v in ex.items() if v['prospective']['revision']!=v['from']['revision']]
    diffs=[k for k,v in retired.items() if e.body(k,v['before'])!=e.body(k,v['during'])]
    print('same-key prospective mismatch:',mismatches,'; retirement body difference:',diffs)
    return mismatches,diffs
if __name__=='__main__':asyncio.run(run_edges())
