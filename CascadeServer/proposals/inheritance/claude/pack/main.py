import json,sys
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from harness import *
w,m=sys.argv[1],sys.argv[2]; W=load(w); L=W['lessons']; mf=R/f'results/maint_{w}.json'
def maintain(p):
    pr='These are a team\'s current notes:\n'+'\n'.join(f"[{l['id']}] {l['title']}. {l['text']}" for l in L)+'\n\nThis message just arrived in ordinary work:\n'+p['event']+'\n\nUpdate the notes only as far as the message warrants. Keep every qualifier that still holds. Reply with one JSON object: {"edits":[{"id":"L?","action":"replace" or "withdraw","text":"full new note text, or empty"}]}. Use an empty list if nothing should change.'
    c=call(pr,'reader-small',system='You maintain a team\'s notes.'); return dict(family=p['family'],edits=(parse(c['text']) or {}).get('edits'),inp=c['inp'],out=c['out'],served=c['served'],raw=c['text'])
if sys.argv[3]=='maint':
    with ThreadPoolExecutor(9) as ex: json.dump(list(ex.map(maintain,W['pert'])),open(mf,'w'),indent=1)
    sys.exit()
J=[]
if sys.argv[3]=='pre':
    J=[dict(W=W,arm=a,case=c,model=m) for c in W['cases'] for a in('H1','H2','H3','H4','H5','X1','X2','X3')]
else:
    MT={x['family']:x['edits'] or [] for x in json.load(open(mf))}
    for p in W['pert']:
        f=p['family']; c=dict(p['post_case'],family=f); up=p.get('env_update') or {}; env=[dict(d,body=up.get(d['id'],d['body'])) for d in W['env']]
        man=[dict(l) for l in L]; auto=[dict(l) for l in L]
        if p['type']!='unchanged': man=[l for l in man if not(l['id']==f and p['new_text'] is None)]; [l.update(text=p['new_text']) for l in man if l['id']==f]
        for e in MT[f]:
            if e.get('action')=='withdraw': auto=[l for l in auto if l['id']!=e['id']]
            elif e.get('action')=='replace' and e.get('text'): [l.update(text=e['text']) for l in auto if l['id']==e['id']]
        S=dict(H1=('H1',L,W['narr']),H3msg=('H3',L,W['narr']+'\n\nLatest message:\n'+p['event']),H4frozen=('H4',L,W['narr']),H5frozen=('H5',L,W['narr']),H6auto=('H5',auto,W['narr']),H6manual=('H5',man,W['narr']))
        J+=[dict(W=W,arm=a,case=c,model=m,lessons=ls,narr=n,env=env,tag='post:'+k) for k,(a,ls,n) in S.items()]
run(J,R/f'results/main_{w}_{m}.jsonl',workers=int(sys.argv[4]))
