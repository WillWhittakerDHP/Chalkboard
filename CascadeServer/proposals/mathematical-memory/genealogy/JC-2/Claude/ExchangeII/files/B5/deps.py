import json,sys
S='/tmp/claude-0/s/285422884652/scratchpad/'
D={}
for l in open(S+'view/GRAPH/decls.jsonl'):
    d=json.loads(l); D[d.get('name')]=d
names=[l.split()[1] for l in open(S+'build/SAMPLE.txt') if l.startswith('### ')]
for n in names:
    d=D.get(n); 
    print(n, {k:(v if not isinstance(v,list) else len(v)) for k,v in d.items() if k not in('name','statement','type','doc')} if d else None)
