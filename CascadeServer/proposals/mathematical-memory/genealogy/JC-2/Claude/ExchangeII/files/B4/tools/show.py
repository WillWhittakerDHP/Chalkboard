import re,sys,os,json
S='/tmp/claude-0/s/285422884652/scratchpad/'
mod={}
for l in open(S+'view/GRAPH/decls.jsonl'):
  j=json.loads(l); mod[j['name']]=j
def path(m):
  for r in ('view/','view/FOUNDATION_SOURCE/'):
    p=S+r+m.replace('.','/')+'.lean'
    if os.path.exists(p): return p
def show(n):
  p=path(mod[n]['module'])
  if not p: return '??'+mod[n]['module']
  L=open(p).read().split('\n'); parts=n.split('.')
  for k in range(1,len(parts)+1):
    s=re.escape('.'.join(parts[-k:]))
    for i,l in enumerate(L):
      if re.match(r'^(@\[.*?\] )?(protected |private |noncomputable )*(theorem|lemma|def|abbrev|structure|inductive|class|instance) '+s+r'(?![\w\'.])',l):
        j=i+1
        while j<len(L) and L[j].strip() and not re.match(r'^(theorem|lemma|def|abbrev|end|section|/--|namespace|@\[)',L[j]): j+=1
        return '\n'.join(L[i:j])
  return '?? not found in '+p
if __name__=='__main__':
  if sys.argv[1]=='sample':
    N=[l.split()[1] for l in open(S+'build/SAMPLE.txt') if l.startswith('### ')]
  else: N=sys.argv[1:]
  for n in N:
    if n in mod: print('--',n,'|',mod[n]['module']); print(show(n))
    else: print('?? unknown',n)
