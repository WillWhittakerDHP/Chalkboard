"""Rebuild one fixed edition from source in dependency order into a clean folder. usage: rebuild.py EDITION [EXTRA_OLEAN_DIR]"""
import os,re,subprocess,sys
S='/tmp/claude-0/s/285422884652/scratchpad/';b=sys.argv[1];src=S+'fixed/'+b;out=S+'chk/'+b;os.makedirs(out,exist_ok=True)
for f in os.listdir(out):
    if f.endswith('.olean'): os.remove(os.path.join(out,f))
M={f[:-5]:open(src+'/'+f).read() for f in os.listdir(src) if f.endswith('.lean')}
imp={m:[x for x in re.findall(r'^import ([\w.]+)',t,re.M) if x in M] for m,t in M.items()};done=set();bad=0
env=dict(os.environ,EXTRA=':'.join([out]+sys.argv[2:]))
while len(done)<len(M):
    for m in [m for m in sorted(M) if m not in done and set(imp[m])<=done]:
        r=subprocess.run([S+'bin/leanv','-o',f'{out}/{m}.olean',m+'.lean'],cwd=src,env=env,capture_output=True,text=True);o=r.stdout+r.stderr
        ax=re.findall(r'axioms: \[([^\]]*)\]',o);odd={a for x in ax for a in re.split(r',\s*',x.strip())}-{'propext','Classical.choice','choice','Quot.sound',''}
        s=len(re.findall(r'\bsorry\b|native_decide|^axiom ',M[m],re.M));print(f'{b}/{m}: exit {r.returncode} axioms printed {len(ax)} odd {sorted(odd)} suspicious words {s}')
        if r.returncode: bad+=1;print('   ',[l for l in o.splitlines() if 'error' in l][:2])
        done.add(m)
print(b,'FAILED' if bad else 'ALL OK',len(M),'files')
