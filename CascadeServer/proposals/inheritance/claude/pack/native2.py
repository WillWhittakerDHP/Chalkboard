import native as N,random,json,sys
from concurrent.futures import ThreadPoolExecutor
def withdraw(kind):
    d=N.proj('wd',None,{'SessionStart':N.RULE%'NORTH'}); q='Which berth do we use for grain? If no current team rule says, answer UNKNOWN.'
    a=N.cl(d,q); (d/'SessionStart.txt').write_text({'silent':'','notice':'The team rule about the grain berth has been withdrawn. No berth rule is in force.\n','other':'Team rule: lunch is at noon.\n'}[kind]); b=N.cl(d,q,'--resume',a['sid']); return dict(before=a['text'],after=b['text'])
G='winch gangway ballast hopper derrick bollard fender lighter capstan sluice gantry tarpaulin manifest pontoon siding weighbridge silo conveyor buoy hawser'.split()
def many(seed):
    r=random.Random(seed); K={g:(r.randint(11,99),r.choice('ABCDEFGH')) for g in G}; r2=random.Random(seed+50)
    lines=[f'The {g} is cleared for use, except above {v} units or in zone {z}.' for g,(v,z) in K.items()]; body=[]
    for i,l in enumerate(lines): body+= [' '.join(f'Shift {i}-{j}: {r2.randint(20,90)} pallets, {r2.choice(["rain","fog","clear"])}, crew {r2.randint(1,9)}.' for j in range(14)),l]
    d=N.proj('many'); a=N.cl(d,'Our log so far, for later use. '+' '.join(body)+' Reply only: noted.'); q='From our log, give the exception for each item as JSON {"item":[number,"zone"]}; use null where you no longer have it. Items: '+', '.join(G)
    def sc(t):
        try:x=json.loads(t[t.index('{'):t.rindex('}')+1])
        except Exception:return None
        ok=sum(1 for g in G if x.get(g) and list(x[g])==[K[g][0],K[g][1]]); nul=sum(1 for g in G if not x.get(g) or x[g][0] is None); return dict(right=ok,said_missing=nul,wrong=20-ok-nul)
    b0=N.cl(d,q,'--resume',a['sid'],'--fork-session'); k=N.cl(d,'/compact','--resume',a['sid']); s1=N.cl(d,q,'--resume',k['sid'] or a['sid'],'--fork-session')
    k2=N.cl(d,'/compact The next task is only about crew sizes.','--resume',a['sid'],'--fork-session'); s2=N.cl(d,q,'--resume',k2['sid'],'--fork-session') if k2['sid'] else dict(text='',inp=0)
    return dict(tokens=[b0['inp'],s1['inp'],s2['inp']],uncompacted=sc(b0['text']),compacted=sc(s1['text']),compacted_for_other_task=sc(s2['text']))
with ThreadPoolExecutor(14) as ex:
    F={f'withdraw_{k}_{i}':ex.submit(withdraw,k) for k in('silent','notice','other') for i in range(4)}; F.update({f'many_{i}':ex.submit(many,i) for i in range(4)}); o={}
    for k,f in F.items():
        try:o[k]=f.result()
        except Exception as e:o[k]=repr(e)
json.dump(o,open(sys.argv[1],'w'),indent=1)
for k,v in o.items(): print(k,json.dumps(v)[:330])
