import json,glob,math,sys
from collections import defaultdict
from harness import R
D={w:dict(key=json.load(open(R/w/'key.json')),pert={p['family']:p for p in json.load(open(R/w/'perturb.json'))},kind={l['id']:l['kind'] for l in json.load(open(R/w/'lessons.json'))}) for w in('worldA','worldB')}
rows=[]
for f in glob.glob(str(R/'results/main_*.jsonl')):
    for l in open(f):
        r=json.loads(l); d=D[r['world']]; post=r['tag'].startswith('post'); arm=r['tag'][5:] if post else r['arm']
        k=d['pert'][r['family']]['post_key'] if post else d['key'][r['case']]
        rows.append(dict(w=r['world'],f=r['family'],kind=d['kind'][r['family']],phase='post' if post else r['case'].split('-')[1],arm=arm,m=r['model'][7:12],ok=r['decision']==k['right'],bad=r['decision']==(k.get('stale') if post else k['seductive']) and r['decision'] is not None,miss=r['decision'] is None,ptype=d['pert'][r['family']]['type'],shown=r['family'] in r['exposed'],got=r['family'] in r['got'],anyread=bool(r['got']),docs=any(str(g).startswith('doc') for g in r['got']),inp=r['inp'],out=r['out'],usd=r['list_usd'],calls=r['rounds'],served=[s for x in r['log'] for s in x['served']]))
def sign(a,b): n=a+b; k=min(a,b); return min(1,2*sum(math.comb(n,i) for i in range(k+1))/2**n) if n else 1
if __name__=='__main__':
    print('rows',len(rows),'missing',sum(r['miss'] for r in rows),'served',dict((s,sum(s in r['served'] for r in rows)) for s in {s for r in rows for s in r['served']}),'list usd',round(sum(r['usd'] for r in rows),2))
    for ph,arms in(('occ',['H1','H2','H3','H4','H5','X1','X2','X3']),('look',['H1','H2','H3','H4','H5','X1','X2','X3']),('post',['H1','H3msg','H4frozen','H5frozen','H6auto','H6manual'])):
        print('\n==',ph)
        for m in('small','large'):
            for a in arms:
                g=[r for r in rows if r['phase'] in(ph,ph+'asion',ph+'alike') and r['arm']==a and r['m']==m]
                b={(r['w'],r['f']):r['ok'] for r in rows if r['phase']==g[0]['phase'] and r['arm']=='H1' and r['m']==m} if g else {}
                if not g: continue
                up=sum(r['ok'] and not b.get((r['w'],r['f']),r['ok']) for r in g); dn=sum((not r['ok']) and b.get((r['w'],r['f']),r['ok']) for r in g)
                kk=' '.join(f"{k[:5]} {sum(r['ok'] for r in g if r['kind']==k)}/{sum(r['kind']==k for r in g)}" for k in('general','contract','preference','instrument','observed','open'))
                print(f"{m} {a:9} right {sum(r['ok'] for r in g):2}/{len(g)} seductive/stale {sum(r['bad'] for r in g):2} | vs H1 +{up} -{dn} p={sign(up,dn):.3f} | {kk} | in {sum(r['inp'] for r in g)//len(g)} out {sum(r['out'] for r in g)//len(g)} calls {sum(r['calls'] for r in g)/len(g):.2f} relevant shown {sum(r['shown'] for r in g)} fetched {sum(r['got'] for r in g)} any read {sum(r['anyread'] for r in g)}")
