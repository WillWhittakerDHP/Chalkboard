import json,re,math,random,hashlib
from collections import Counter
U=json.load(open('units.json'));full=lambda s:next(u for u in U if u.endswith('.'+s))
T={b.split('\n')[0].strip():b for b in open('UNITS.txt').read().split('### ')[1:]}
toks={u:set(re.findall(r'(?:Cascade|Inquiry|Organization)\.[\w.]+|Finite\w*|Nonempty|Injective|finrank|Preorder',T[u].split('\n',1)[1])) for u in U}
df=Counter(t for s in toks.values() for t in s)
def match(a,b): return sum(1/df[t] for t in toks[a]&toks[b])/math.sqrt((1+len(toks[a]))*(1+len(toks[b])))
P=[(a,b) for i,a in enumerate(U) for b in U[i+1:]]
def top(L,k=3):
    c=Counter();o=[]
    for s,a,b in L:
        if c[a]<1 and c[b]<1: o.append((a,b));c[a]+=1;c[b]+=1
        if len(o)==k: return o
G=top(json.load(open('genealogy.json')));M=top(sorted([(match(a,b),a,b) for a,b in P],reverse=True))
R=random.Random(977).sample(P,3);E=[tuple(full(x) for x in p) for p in json.load(open('expert.json'))]
key={};
for n,L in(('genealogy',G),('matching',M),('random',R),('expert',E)):
    for a,b in L: key.setdefault(tuple(sorted((a,b))),[]).append(n)
L=list(key);random.Random(4242).shuffle(L)
json.dump([{'id':f'P{i+1:02d}','a':a,'b':b,'by':key[(a,b)]} for i,(a,b) in enumerate(L)],open('PAIRKEY.json','w'),indent=1)
open('PAIRS.txt','w').write('\n'.join(f'P{i+1:02d}\t{a}\t{b}' for i,(a,b) in enumerate(L)))
print(len(L),'distinct pairs');print(open('PAIRS.txt').read());print(Counter(x for v in key.values() for x in v), 'shared',sum(len(v)>1 for v in key.values()))
