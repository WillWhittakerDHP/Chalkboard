"""Partner-selection trial: 24 units drawn by program from the reader view, one per part; every method ranks the same 276 pairs."""
import json,random,hashlib,re
from collections import Counter,defaultdict
S='/tmp/claude-0/s/285422884652/scratchpad/'
D={}
for l in open(S+'view/GRAPH/decls.jsonl'):
    d=json.loads(l);D[d['name']]=d
ub=Counter(u for d in D.values() for u in set(d['uses']))
samp=set(json.load(open(S+'sample.json')));spent=('Inspection','JointIdentification')
part=lambda n:'.'.join([p for p in D[n]['module'].split('.') if p not in('CascadeMemory','Cascade')][:2])
elig=[n for n,d in D.items() if d['kind']=='theorem' and d['module'].startswith('CascadeMemory') and '_private' not in n and n not in samp and ub[n]>=2 and 3<=len(d['uses'])<=25 and not any(x in d['module'].split('.') for x in spent) and 'Examples' not in n and 'Limits' not in n]
by=defaultdict(list)
for n in elig: by[part(n)].append(n)
near=('Inquiry','Settling','Choice','Support','Observation','Withdrawal','Family','State','Organization','Histories','Answer','Records','Reference','Dynamics','Sufficiency','ChoiceSystem','Agreement','Relational')
parts=sorted(p for p in by if p.split('.')[0] in near)
R=random.Random(20261227);chosen=R.sample(parts,24);U=[R.choice(sorted(by[p])) for p in chosen]
json.dump(U,open('units.json','w'),indent=1);print(len(elig),'eligible',len(parts),'parts; units',len(U))
q=', '.join('`'+u for u in U);mods=sorted({D[u]['module'] for u in U})
open('St.lean','w').write('import Lean\n'+''.join(f'import {m}\n' for m in mods)+f'''open Lean Meta
set_option pp.fullNames true
run_cmd Elab.Command.liftTermElabM do
  for n in [{q}] do
    let c ← getConstInfo n
    IO.println s!"### {{n}}\\n{{← ppExpr c.type}}\\n"
''')
# genealogy: overlap of everything two results descend from, weighted by rarity. matching: overlap of the constants in the statements themselves.
anc={}
def A(n):
    if n in anc: return anc[n]
    s=set();st=[n]
    while st:
        for u in D.get(st.pop(),{'uses':[]})['uses']:
            if u not in s and u in D: s.add(u);st.append(u)
    anc[n]=s;return s
import math
reach=Counter()
for u in U: 
    for a in A(u): reach[a]+=1
def gen(a,b): return sum(1/math.log(2+ub[x]) for x in A(a)&A(b))/math.sqrt(1+len(A(a)))/math.sqrt(1+len(A(b)))
json.dump(sorted([(gen(a,b),a,b) for i,a in enumerate(U) for b in U[i+1:]],reverse=True),open('genealogy.json','w'))
