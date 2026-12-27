"""Score one reader. An answer counts only if: the task's own text is unchanged up to the goal and in the goal's statement, it compiles, the goal's
type is the task's type, the claimed theorem has standard axioms and no sorry, and the trace shows no leak. usage: score.py READER CONDITION"""
import os,re,subprocess,sys,json,shutil
S='/tmp/claude-0/s/285422884652/scratchpad/';rid,cond=sys.argv[1:3];only=sys.argv[3:]
src=S+'answers/'+rid;out=S+'chk/answers/'+rid;os.makedirs(out,exist_ok=True);theory=S+f'cond/{cond}/ol' if cond!='K0' else ''
norm=lambda t:re.sub(r'\s+',' ',re.sub(r'/-.*?-/|--[^\n]*','',t,flags=re.S)).strip()
def run(cwd,args,extra): return subprocess.run(args,cwd=cwd,env=dict(os.environ,EXTRA=extra),capture_output=True,text=True)
def typ(cwd,mod,extra):
    f=f'{out}/Q_{mod}.lean';open(f,'w').write(f'import {mod}\nopen Lean\nrun_cmd do\n  let some c := (← getEnv).find? `Task.goal | IO.println "NOGOAL"\n  let ty := c.type.instantiateLevelParams c.levelParams ((List.range c.levelParams.length).map fun i => .param (.num `u i))\n  IO.println s!"TYPE {{ty.hash}}"\n')
    r=run(out,[S+'bin/leanv',f],extra);m=re.search(r'TYPE (\d+)',r.stdout+r.stderr);return m and m.group(1)
res={}
for i in range(1,21):
    t=f'T{i:02d}'
    if only and t not in only: continue
    p=f'{src}/{t}.lean'
    if not os.path.exists(p): res[t]='none';continue
    task=open(S+f'tasks/{t}.lean').read();a=open(p).read()
    body=task[re.search(r'^(?!import)\S',task,re.M).start():];k=body.rindex('theorem goal');defs,goal=norm(body[:k]),norm(re.sub(r':=\s*by\s+sorry.*$','',body[k:],flags=re.S))
    na=norm(a)
    if not all(x in na for x in re.findall(r'\S.{0,400}?(?= (?:def|abbrev|structure|inductive|theorem|instance|variable|open|namespace) |$)',defs)) or goal not in na: res[t]='TEXT CHANGED';continue
    odir=out+'/ol';os.makedirs(odir,exist_ok=True);r=run(src,[S+'bin/leanv','-o',f'{odir}/{t}.olean',t+'.lean'],theory)
    if r.returncode: res[t]='does not compile';continue
    tdir=S+'chk/tasktypes';os.makedirs(tdir,exist_ok=True)
    if not os.path.exists(f'{tdir}/{t}.olean'): run(S+'tasks',[S+'bin/leanv','-o',f'{tdir}/{t}.olean',t+'.lean'],'')
    if typ(out,t,odir+(':'+theory if theory else ''))!=typ(out,t,tdir): res[t]='STATEMENT CHANGED';continue
    name='Task.disproof' if re.search(r'theorem disproof',a) else 'Task.goal'
    r=run(S,[S+'bin/tracetask',t,name],odir+(':'+theory if theory else ''));o=r.stdout+r.stderr
    ax=re.search(r'axioms \[([^\]]*)\]',o);odd=set(re.split(r',\s*',ax.group(1)))-{'propext','Classical.choice','Quot.sound','choice',''} if ax else {'?'}
    leak='' if 'no LEAK' in o else re.search(r'LEAK.*',o).group(0)[:300] if 'LEAK' in o else 'NO TRACE'
    res[t]=('refuted' if name.endswith('disproof') else 'proved') if not odd else f'ODD AXIOMS {odd}'
    v=re.search(r'view theorems reached: (\d+)',o);res[t]+=f' | view theorems {v and v.group(1)} | {("outside modules: "+leak) if leak else "no other module"}'
for t,x in res.items(): print(f'{rid}\t{cond}\t{t}\t{x}',flush=True)
