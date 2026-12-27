import json,sys,re,os
S='/tmp/claude-0/s/285422884652/scratchpad/'
D={}
for l in open(S+'view/GRAPH/decls.jsonl'):
    d=json.loads(l); D[d['name']]=d
names=[l.split()[1] for l in open(S+'build/SAMPLE.txt') if l.startswith('### ')]
def path(m):
    for r in ('view/','view/FOUNDATION_SOURCE/'):
        p=S+r+m.replace('.','/')+'.lean'
        if os.path.exists(p): return p
KW=r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable |scoped )*(?:theorem|lemma|def|abbrev|structure|inductive|instance|class)\s+'
def src(n):
    p=path(D[n]['module'])
    if not p: return '-- NOFILE '+n+' '+D[n]['module']
    L=open(p).read().split('\n')
    parts=n.split('.')
    for k in range(1,len(parts)+1):
        s=re.escape('.'.join(parts[-k:]))
        for i,l in enumerate(L):
            if re.match(KW+s+r'(?![\w.\'])',l):
                j=i+1
                while j<len(L) and not re.match(r'^(@\[|theorem|lemma|def|abbrev|structure|inductive|instance|class|private|protected|noncomputable|/-|end |section|namespace|variable|open|#|omit)',L[j]): j+=1
                return '\n'.join(L[i:j]).rstrip()
    return '-- NOTFOUND '+n+' in '+p
def closure(ns,pred):
    seen=[];st=list(ns)
    while st:
        x=st.pop()
        if x in seen or x not in D: continue
        seen.append(x)
        for u in D[x]['uses']: 
            if u in D and pred(u): st.append(u)
    return seen
