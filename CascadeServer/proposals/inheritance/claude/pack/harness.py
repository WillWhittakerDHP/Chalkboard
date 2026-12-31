"""CE-599 Claude leg: fresh headless readers, one decision each. Fixed protocol; no tools, no files, no memory."""
import json,os,re,subprocess,sys,math,hashlib,random,time,tempfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
R=Path(__file__).resolve().parent.parent
SYS="You are an engineer who joined this team today. Answer only in the JSON form you are asked for."
FORM=('Reply with ONE JSON object and nothing else. Either decide:\n{"choice":"A|B|C|D","because":"at most 30 words","confidence":0-100}\n'
 'or first ask for material you were offered (at most %d more time(s)):\n%s')
STOP=set("a an and are as at be been but by can could did do does for from had has have he her his how i if in into is it its more most no not of off on one only or our out over she should so some than that the their them then there these they this to too two up us was we were what when which who why will with would you your".split())
def toks(s): 
    return [w[:-1] if w.endswith('s') and len(w)>4 else w for w in re.findall(r"[a-z]+",s.lower()) if w not in STOP and len(w)>2]
def rank(q,docs):
    """plain BM25 over eligible docs only: {id:text} -> ids by score, ties by id"""
    D={k:toks(v) for k,v in docs.items()}; n=len(D); av=sum(map(len,D.values()))/max(n,1)
    df={}; 
    for t in D.values():
        for w in set(t): df[w]=df.get(w,0)+1
    qs=set(toks(q)); s={}
    for k,t in D.items():
        s[k]=sum(math.log(1+(n-df[w]+.5)/(df[w]+.5))*t.count(w)*2.2/(t.count(w)+1.2*(.25+.75*len(t)/av)) for w in qs if w in t)
    return sorted(s,key=lambda k:(-s[k],k)),s
def load(w):
    d=R/w; g=lambda f:json.loads((d/f).read_text())
    return dict(name=w,lessons=g('lessons.json'),env=g('env.json'),cases=g('cases.json'),key=g('key.json'),pert=g('perturb.json'),narr=(d/'narrative.md').read_text())
def call(prompt,model,system=SYS,effort='medium'):
    cmd=['claude','-p','--model',os.environ[model.replace('-','_').upper()],'--system-prompt',system,'--tools','','--strict-mcp-config','--disable-slash-commands','--setting-sources','','--no-session-persistence','--effort',effort,'--output-format','stream-json','--verbose']
    for a in range(3):
        t=time.time()
        try: p=subprocess.run(cmd,input=prompt,capture_output=True,text=True,timeout=240,cwd=tempfile.gettempdir()+'/ce599-empty')
        except subprocess.TimeoutExpired: continue
        served=set(); res=None
        for l in p.stdout.splitlines():
            try:e=json.loads(l)
            except Exception: continue
            if e.get('type')=='assistant': served.add(e['message'].get('model'))
            if e.get('type')=='result': res=e
        if res and not res.get('is_error'):
            u=res['usage']
            return dict(text=res['result'],served=sorted(served),inp=u['input_tokens']+u['cache_creation_input_tokens']+u['cache_read_input_tokens'],out=u['output_tokens'],list_usd=res.get('total_cost_usd'),sec=round(time.time()-t,1),attempt=a+1)
        time.sleep(4)
    return dict(text='',served=[],inp=0,out=0,list_usd=0,sec=0,attempt=3,error=(p.stdout+p.stderr)[-300:] if 'p' in dir() else 'timeout')
def parse(t):
    m=re.search(r'\{.*\}',t,re.S)
    if not m: return None
    try:return json.loads(m.group(0))
    except Exception:
        m2=re.search(r'"choice"\s*:\s*"([A-D])"',t); return {"choice":m2.group(1)} if m2 else None
def optional(W,arm,case,lessons,narr):
    """returns (text shown, readable extra {id:text}, lookup corpus or None, exposed ids)"""
    L={l['id']:l for l in lessons}; tgt=case['family']; show=lambda i:f"- [{i}] {L[i]['title']}. {L[i]['text']}"
    if arm=='H1': return '',{},None,[]
    if arm=='H2': return ('This work continues engagement EN-041 (earlier participants p-1, p-2, p-3). Its records can be looked up.',{},narr,[])
    if arm=='H3': return 'Account of the team\'s year:\n\n'+narr,{},None,sorted(L)
    if arm=='H4': return 'Team notes:\n'+'\n'.join(show(i) for i in sorted(L)),{},None,sorted(L)
    if arm in('H5','H5k1'):
        o,_=rank(case['task']+' '+' '.join(case['options'].values()),{i:L[i]['title']+' '+L[i]['text'] for i in L}); k=2 if arm=='H5' else 1
        return 'Team notes selected for this task:\n'+'\n'.join(show(i) for i in o[:k])+'\nOther notes, titles only (readable by id): '+'; '.join(f"[{i}] {L[i]['title']}" for i in sorted(o[k:])),{i:L[i]['text'] for i in o[k:]},None,o[:k]
    if arm=='X1': return ('Team notes:\n'+show(tgt),{},None,[tgt]) if tgt in L else ('',{},None,[])
    if arm=='X2':
        r=random.Random(case['id']); o=r.choice([i for i in sorted(L) if i!=tgt]); return 'Team notes:\n'+show(o),{},None,[o]
    if arm=='X3': return 'Team notes, titles only (readable by id): '+'; '.join(f"[{i}] {L[i]['title']}" for i in sorted(L)),{i:L[i]['text'] for i in L},None,[]
    raise ValueError(arm)
def trial(W,arm,case,model,lessons=None,narr=None,env=None,tag='pre',rep=0,rounds=2):
    lessons=lessons if lessons is not None else W['lessons']; narr=narr or W['narr']; env=env or W['env']
    opt,extra,look,exposed=optional(W,arm,case,lessons,narr); E={d['id']:d for d in env}
    r=random.Random(f"{W['name']}{case['id']}{rep}"); perm=list('ABCD'); r.shuffle(perm) # shown letter i -> original perm[i]
    base='Your task:\n'+case['task']+'\n\nOptions:\n'+'\n'.join(f"{s}. {case['options'][o]}" for s,o in zip('ABCD',perm))
    base+='\n\nCurrent team documents, titles only (readable by id): '+'; '.join(f"[{i}] {E[i]['title']}" for i in E)
    if opt: base+='\n\n'+opt
    ask='{"read":["id",...]}  (up to 3 ids)'+('\n{"lookup":"id or words"}' if look else ''); log=[]; got=[]; dec=None
    for n in range(rounds+1):
        c=call(base+'\n\n'+(FORM%(rounds-n,ask) if n<rounds else FORM.split('\nor first')[0]),model); a=parse(c['text']); log.append({**c,'parsed':a})
        if a and a.get('choice') in list('ABCD'): dec=perm['ABCD'.index(a['choice'])]; break
        if not a: break
        add=''
        for i in (a.get('read') or [])[:3]:
            i=str(i).strip('[]'); t=E[i]['body'] if i in E else extra.get(i); add+=f"\n[{i}] {t if t else 'no such item'}"; got.append(i)
        if look and a.get('lookup'):
            P={f'par{k:02d}':p for k,p in enumerate(x for x in look.split('\n\n') if x.strip())}; o,s=rank(str(a['lookup']),P); h=[i for i in o[:2] if s[i]>0]; got+=['lookup:'+str(a['lookup'])]+h
            add+='\n'+('\n'.join(P[i] for i in h) or 'No matching record.')
        base+='\n\nYou asked for: '+json.dumps({k:v for k,v in a.items() if k in('read','lookup')})+add
    return dict(world=W['name'],case=case['id'],family=case['family'],arm=arm,model=model,tag=tag,rep=rep,decision=dec,exposed=exposed,got=got,rounds=len(log),inp=sum(x['inp'] for x in log),out=sum(x['out'] for x in log),list_usd=sum(x['list_usd'] or 0 for x in log),log=log)
def run(jobs,out,workers=10):
    Path(tempfile.gettempdir()+'/ce599-empty').mkdir(exist_ok=True); out=Path(out); done=set()
    kid=lambda j:(j['W']['name'],j['case']['id'],j['arm'],j['model'],j.get('tag','pre'),j.get('rep',0))
    if out.exists():
        for l in out.read_text().splitlines():
            r=json.loads(l)
            if r['decision']: done.add((r['world'],r['case'],r['arm'],r['model'],r['tag'],r['rep']))
    todo=[j for j in jobs if kid(j) not in done]; random.Random(599).shuffle(todo); print(len(jobs),'planned',len(todo),'to run',flush=True)
    with ThreadPoolExecutor(workers) as ex, out.open('a') as f:
        for n,r in enumerate(ex.map(lambda j:trial(**j),todo)):
            f.write(json.dumps(r)+'\n'); f.flush()
            if n%50==49: print(n+1,flush=True)
