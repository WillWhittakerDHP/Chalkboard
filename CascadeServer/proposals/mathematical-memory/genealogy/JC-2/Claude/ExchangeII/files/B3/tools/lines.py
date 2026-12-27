import json,re,os
S='/tmp/claude-0/s/285422884652/scratchpad/'
D={};U={}
for l in open(S+'view/GRAPH/decls.jsonl'):
    d=json.loads(l); D[d['name']]=d
for n,d in D.items():
    for u in d['uses']: U.setdefault(u,set()).add(n)
smp=[l.split()[1] for l in open(S+'build/SAMPLE.txt') if '(theorem)' in l and l.startswith('### ')]
cache={}
def size(n):
    m=D[n]['module']
    if m not in cache:
        for r in ['view/','view/FOUNDATION_SOURCE/']:
            p=S+r+m.replace('.','/')+'.lean'
            if os.path.exists(p): cache[m]=open(p).read().split('\n');break
        else: cache[m]=[]
    T=cache[m]; last=n.split('.')[-1]
    for i,t in enumerate(T):
        k=re.match(r'^(?:@\[.*?\]\s*)?(?:private |protected |omit .* in )*(?:theorem|lemma)\s+(\S+)',t)
        if k and k.group(1).split('.')[-1]==last:
            j=i+1
            while j<len(T) and T[j].strip() and T[j].startswith(' '): j+=1
            return j-i
    return 0
dep=set();st=list(smp)
while st:
    n=st.pop()
    for u in D[n]['uses']:
        if u in D and u not in dep and D[u]['kind']=='theorem' and u not in smp: dep.add(u);st.append(u)
rec=[n for n in smp if not n.endswith('sufficient_records_iff')]
print('sample lines',sum(map(size,smp)),'support theorems',len(dep),'lines',sum(map(size,dep)))
# without records
dep2=set();st=list(rec)
while st:
    n=st.pop()
    for u in D[n]['uses']:
        if u in D and u not in dep2 and D[u]['kind']=='theorem' and u not in smp: dep2.add(u);st.append(u)
print('support of the 49:',len(dep2),sum(map(size,dep2)))
# support used by nothing else
X=set(dep2)
ch=True
while ch:
    ch=False
    for n in list(X):
        if any(u not in X and u not in smp for u in U.get(n,())): X.remove(n);ch=True
print('of these used only for the sample:',len(X),sum(map(size,X)))
C=open('Comparison.lean').read()
parts=re.split(r'\n(?=theorem |open .* in\ntheorem )',C); mine={}
for q in parts:
    k=re.search(r'theorem (\S+)',q)
    if k and q.lstrip().startswith(('theorem','open')):
        L=q.split('\n'); i=next(i for i,l in enumerate(L) if l.startswith('theorem'));j=i+1
        while j<len(L) and L[j].strip() and L[j].startswith(' '): j+=1
        mine[k.group(1).split('.')[-1]]=j-i
for n in smp: print(n.split('.')[-1],size(n),mine.get(n.split('.')[-1]))
print(sum(size(n) for n in smp),sum(mine.values()))
