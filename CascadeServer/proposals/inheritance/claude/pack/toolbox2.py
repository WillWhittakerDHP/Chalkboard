"""Remaining JC-3 instruments: Q1 near/far anchors, Q4 missing corner, F6 transposed profiles, R1 index of the instruments, M3 fewest instruments."""
import json,random,itertools,math
from collections import Counter,defaultdict
from toolbox import G,world,rng
O={}
P=world(); g=G(P); L=[x for x in P if x[0]=='l']; SS={x:{k for k in g.row[x] if k[0]=='s'} for x in P}
# Q1: target unknown; we know one lesson that resembles it (near) and one that doesn't (far). How far does each anchor shrink the pool?
r=random.Random(1); near=[];both=[];kept=0;n=0
for _ in range(400):
    t=r.choice(L); N=[x for x in L if x!=t and len(SS[x]&SS[t])/len(SS[x]|SS[t])>=.5]; F=[x for x in L if x!=t and len(SS[x]&SS[t])/len(SS[x]|SS[t])<=.1]
    if not N or not F: continue
    a,b=r.choice(N),r.choice(F); j=lambda x,y:len(SS[x]&SS[y])/len(SS[x]|SS[y]); A={x for x in L if x!=a and j(x,a)>=.5}; B={x for x in A if j(x,b)<=.1}
    n+=1; near.append(len(A)); both.append(len(B)); kept+=t in B
O['Q1_near_far']=dict(trials=n,pool=len(L),near_only=round(sum(near)/n,1),near_and_far=round(sum(both)/n,1),target_kept=kept)
# Q4 missing corner on independent small tables: conditions x remedies tried; truth has row/column structure plus exceptions
def corner(seed,noise):
    r=random.Random(seed); R=range(8); C=range(8); ro=[r.random()<.5 for _ in R]; co=[r.random()<.5 for _ in C]
    truth={(i,j):((ro[i]==co[j]) if r.random()>noise else r.random()<.5) for i in R for j in C}; obs={k for k in truth if r.random()<.6}; hit=tot=0; base=0
    for i,j in truth:
        if (i,j) in obs: continue
        v=[(truth[i,b]==truth[a,b])==truth[a,j] for a in R for b in C if a!=i and b!=j and {(i,b),(a,j),(a,b)}<=obs]
        if not v: continue
        tot+=1; hit+=(sum(v)*2>=len(v))==truth[i,j]; m=[truth[k] for k in obs]; base+=(sum(m)*2>=len(m))==truth[i,j]
    return hit,base,tot
for nz in(0,.3,1): h=[corner(s,nz) for s in range(200)]; t=sum(x[2] for x in h); O[f'Q4_missing_corner_noise_{nz}']=dict(vacant=t,three_corners_right=round(sum(x[0] for x in h)/t,3),majority_guess_right=round(sum(x[1] for x in h)/t,3))
# F6 transpose: one source across lessons. Shared by many via a single intermediary, or by independent routes?
col={}
for s in [x for x in P if x[0]=='s']:
    U=[x for x in L if s in g.row[x]]; direct=[x for x in U if s in P[x]]; thru=Counter(y for x in U for y in P[x] if y[0]=='l' and s in g.row[y]); col[s]=(len(U),len(direct),(thru.most_common(1)[0][1] if thru else 0))
O['F6_transposed']=dict(sources=len(col),reach_ge_10_but_direct_le_2=sum(u>=10 and d<=2 for u,d,_ in col.values()),example=max(col.items(),key=lambda kv:kv[1][0]-10*kv[1][1]),reading='a source can look widely confirmed when one or two lessons carry it to all the others')
# R1/M3: index the instruments by what they rest on, then find the fewest that answer a set of inheritance questions
I=dict(units=(),edges=('units',),rows=('edges',),sets=('rows',),primes=('rows',),score=('rows',),address=('score',),supports=('edges',),invalidate=('supports',),exclude=('sets',),gcd=('primes',),shared=('sets',),tolerant=('sets',),digest=('units',),cursor=('digest',),prefilter=('units',),nextq=('sets',),joint=('units',),corner=('units',),sampler=('address',))
h=G(I); Q=dict(what_falls=['invalidate'],same_source=['shared','gcd'],changed_text=['cursor'],damaged_clue=['tolerant'],no_hidden_effect=['prefilter'],one_safe_action=['joint'],untried_combination=['corner'],what_to_ask_next=['nextq'])
best=min((c for c in itertools.product(*Q.values())),key=lambda c:len(set().union(*(set(h.row[x]) for x in c)))); need=set().union(*(set(h.row[x]) for x in best))
O['R1_M3']=dict(instruments=len(I),index_checks=h.check(),fewest_for_8_questions=sorted(need),count=len(need),not_needed=sorted(set(I)-need),if_edges_wrong_recheck=len(h.rev['edges']))
print(json.dumps(O,indent=1))
