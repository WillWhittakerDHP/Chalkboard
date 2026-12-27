from src import *
import re
s=open('B5Compare.lean').read()
m=re.findall(r'^theorem (\S+) :\s+type_of% @(\S+) ',s,re.M)
print(len(m)); T=[n for n in names if D[n]['kind']=='theorem']
used=set()
for a,b in m:
    c=[n for n in T if n==b or n.endswith('.'+b)]
    if len(c)!=1: print('??',a,b,c)
    else: used.add(c[0])
print('missing',[n for n in T if n not in used])
open('rnames.txt','w').write(' '.join('B5.Compare.'+a for a,b in m)); 
json.dump([[c,a] for a,b in m for c in T if c==b or c.endswith('.'+b)],open('map.json','w'))
