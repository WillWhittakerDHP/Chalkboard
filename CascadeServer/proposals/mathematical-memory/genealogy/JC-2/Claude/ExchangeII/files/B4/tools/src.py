import json,re
S='/tmp/claude-0/s/285422884652/scratchpad/'
names=[l.split()[1] for l in open(S+'build/SAMPLE.txt') if l.startswith('### ')]
d={}
for l in open(S+'view/GRAPH/decls.jsonl'):
  j=json.loads(l); n=j.get('name') or j.get('n')
  if n in names: d[n]=j
for n in names:
  j=d.get(n); print(n, {k:(v if not isinstance(v,(list,str)) or len(v)<140 else str(v)[:900]) for k,v in (j or {}).items() if k!='name'})
