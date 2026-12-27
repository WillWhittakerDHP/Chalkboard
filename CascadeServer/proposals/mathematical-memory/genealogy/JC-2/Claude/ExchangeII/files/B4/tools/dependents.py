import re,os,subprocess,time
S='/tmp/claude-0/s/285422884652/scratchpad/'; B4=S+'lines/B4/'
ed={os.path.relpath(os.path.join(d,f),B4+'edited')[:-5].replace('/','.') for d,_,fs in os.walk(B4+'edited') for f in fs}
dep=[]
for d,_,fs in os.walk(S+'view/CascadeMemory'):
  for f in fs:
    p=os.path.join(d,f); m=os.path.relpath(p,S+'view')[:-5].replace('/','.')
    if f.endswith('.lean') and m not in ed and ed&set(re.findall(r'^import (\S+)',open(p).read(),re.M)): dep.append((m,p))
print('direct importers',len(dep)); t=time.time(); ok=0; bad=[]; n=0
for m,p in sorted(dep):
  if time.time()-t>420: break
  n+=1
  r=subprocess.run([S+'bin/leanv','-R',S+'view/',p],env=dict(os.environ,EXTRA=B4+'build'),capture_output=True,text=True)
  if r.returncode: bad.append((m,r.stdout[:500]))
  else: ok+=1
print('checked',n,'ok',ok); [print(*b) for b in bad]
