"""Baseline health counts for the pinned corpus, and what our additions would change. Closed subjects are left out. Prints counts only."""
import sys,os,re,collections
sys.path.insert(0,'/tmp/claude-0/s/285422884652/scratchpad/jc2')
import corpus as c
S='/tmp/claude-0/s/285422884652/scratchpad'
def grp(i):
    d=c.dev(i)
    return None if d in c.CLOSED else 'Inquiry' if d=='Inquiry' else 'Rest'
K=collections.defaultdict(collections.Counter);users=collections.defaultdict(list);cross=collections.Counter();tot=collections.Counter()
G=[grp(i) for i in range(len(c.names))]
for i,g in enumerate(G):
    if not g: continue
    K[g][c.kind[i]]+=1
    ub={a for a,_ in c.used_by[i] if G[a] and a!=i}
    users[g].append((len(ub),i))
    if ub: tot[g]+=1
    if any(c.dev(a)!=c.dev(i) for a in ub): cross[g]+=1
print('modules left out as closed:',sum(1 for m in c.mname if any(x in m.split('.') for x in c.CLOSED)))
kinds=sorted({k for v in K.values() for k in v})
print('kinds',kinds)
for g in ('Inquiry','Rest'):
    u=sorted((n for n,_ in users[g]),reverse=True);s=sum(u);N=len(u)
    print(g,'declarations',N,dict(K[g]),'| used by something',tot[g],'| used from another subject',cross[g],'| share of all uses landing on the top 1%%: %.2f'%(sum(u[:max(1,N//100)])/max(1,s)))
root='/home/user/chalkboard/CascadeMemory';L=collections.Counter();P=collections.Counter()
for d,_,fs in os.walk(root):
    rel=os.path.relpath(d,root).split(os.sep)[0]
    if rel in c.CLOSED or rel=='consolidation': continue
    for f in fs:
        if f.endswith('.lean') and os.path.splitext(f)[0] not in c.CLOSED:
            g='Inquiry' if rel=='Inquiry' or f=='Inquiry.lean' else 'Rest'
            L[g]+=sum(1 for _ in open(os.path.join(d,f),encoding='utf8'));P[g]+=1
print('Lean files',dict(P),'lines',dict(L))
add={'joint':['lines/G1/Main.lean','lines/VG/G1.lean','recip3/Fair.lean'],'short lists':['growlib/ShortLists.lean','recip3/Sharper.lean','lines/G2/Main.lean','lines/VG/G2.lean','fixed/B1/Tools.lean','fixed/B1/Acts.lean','fixed/B1/Lists.lean'],'sayings':['lines/G3/Main.lean','lines/VG/G3.lean'],'regrettable':['lines/RC/Main.lean'],'local safety':['lines/RE/Main.lean']}
for k,fs in add.items():
    t=''.join(open(f'{S}/{f}',encoding='utf8').read() for f in fs)
    print('new',k,'lines',t.count('\n'),'theorems',len(re.findall(r'^(?:theorem|lemma) ',t,re.M)),'definitions',len(re.findall(r'^(?:noncomputable )?(?:def|abbrev|structure|inductive|class) ',t,re.M)))
