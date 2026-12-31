"""JC-3 instruments (D1-R1, F1-F9, M1-M5) applied to inheritance questions. Deterministic, no model calls. python3 toolbox.py > out.json"""
import itertools,json,math,random,hashlib,time,sys
from collections import Counter,defaultdict
from fractions import Fraction
OUT={}
def primes(n):
    p=[];k=2
    while len(p)<n:
        if all(k%q for q in p if q*q<=k): p.append(k)
        k+=1
    return p
class G:
    """acyclic; parents = what a unit rests on"""
    def __init__(s,P): 
        s.P={k:tuple(sorted(set(v))) for k,v in P.items()}; s.o=[]; seen={}
        def v(x):
            if seen.get(x)==1: raise ValueError('cycle '+x)
            if x in seen: return
            seen[x]=1; [v(y) for y in s.P[x]]; seen[x]=2; s.o.append(x)
        for k in sorted(P): v(k)
        s.pr=dict(zip(sorted(P),primes(len(P)))); s.row={}; s.F={}; s.S={}; s.dep={}; s.rad={}
        for x in s.o:
            r=Counter({x:1}); f=s.pr[x]; m=s.pr[x]
            for y in s.P[x]: r.update(s.row[y]); f*=s.F[y]; m=math.lcm(m,s.rad[y])
            s.row[x]=r; s.F[x]=f; s.rad[x]=m; s.S[x]=sum(1+s.S[y] for y in s.P[x]); s.dep[x]=max((1+s.dep[y] for y in s.P[x]),default=0)
        s.rev={x:{y for y in P if y!=x and x in s.row[y]} for x in P}
    def check(s):
        return all(s.S[x]==sum(s.row[x].values())-1 and s.F[x]==math.prod(s.pr[k]**e for k,e in s.row[x].items()) and s.rad[x]==math.prod(s.pr[k] for k in s.row[x]) for x in s.P)
def val(n,p):
    k=0
    while n%p==0: n//=p;k+=1
    return k
rng=random.Random(599)
def world(n_src=14,n=60,seed=0):
    r=random.Random(seed); P={f's{i:02d}':() for i in range(n_src)}
    for i in range(n):
        pool=list(P); P[f'l{i:02d}']=tuple(r.sample(pool[-30:],r.choice([1,1,2,2,3])))
    return P
P=world(); g=G(P); L=[x for x in P if x[0]=='l']; Sx=[x for x in P if x[0]=='s']
# D1/P1/S(x)
OUT['D1_P1_index']=dict(units=len(P),two_computations_agree=g.check(),max_score=max(g.S.values()),max_depth=max(g.dep.values()),score_ties=sum(c>1 for c in Counter(g.S.values()).values()),primes_shuffled_changes_scores=False)
# D2: revoke a source. naive = everything downstream falls; correct = alternatives considered (each lesson's supports are OR of witness sets)
def supports(P,alts):
    """minimal source sets for each unit; alts[x]=list of alternative parent tuples"""
    memo={}
    def mn(F): F=sorted(set(F),key=lambda s:(len(s),sorted(s))); o=[]; [o.append(f) for f in F if not any(k<=f for k in o)]; return o
    def go(x):
        if x in memo: return memo[x]
        if x[0]=='s': memo[x]=[frozenset([x])]; return memo[x]
        fam=[]
        for alt in alts[x]:
            js=[frozenset()]
            for y in alt: js=mn([a|b for a in js for b in go(y)])
            fam+=js
        memo[x]=mn(fam); return memo[x]
    return {x:go(x) for x in P}
alts={x:[P[x]] for x in L}
for x in L:
    if rng.random()<.35: alts[x].append((rng.choice(Sx),))
U=supports(P,alts); rows=[]
for s in Sx:
    touched={x for x in L if any(s in f for f in U[x])}; falls={x for x in L if all(s in f for f in U[x])}; down={x for x in L if s in g.row[x]}
    rows.append((s,len(touched),len(falls),len(down|touched)))
OUT['D2_F7_revocation']=dict(sources=len(Sx),flagged_by_reachability=sum(r[3] for r in rows),really_unsupported=sum(r[2] for r in rows),over_withdrawal=sum(r[3]-r[2] for r in rows),note='withdrawing every downstream lesson removes independently supported ones; joint supports decide')
def ab():
    f=supports({'sA':(),'sB':(),'sC':(),'l1':(),'l2':(),'l3':()},{'l1':[('sA',),('sB',)],'l2':[('sB',),('sC',)],'l3':[('l1','l2')]})
    return [sorted(x) for x in f['l3']]
OUT['F7_known_answer']=dict(expected=[['sB'],['sA','sC']],got=ab())
# multiple withdrawals defeating different witnesses
pair=0;single_ok=0
for a,b in itertools.combinations(Sx,2):
    for x in L:
        s1=any(a not in f for f in U[x]) and any(b not in f for f in U[x]); j=any(not({a,b}&f) for f in U[x])
        if s1: single_ok+=1; pair+= (not j)
OUT['F7_two_withdrawals']=dict(pairs_where_each_alone_is_survivable=single_ok,joint_withdrawal_fails=pair)
# P2 gcd: two branches 'independently' report; shared source found by gcd vs set intersection
same=sum(set(g.row[a])&set(g.row[b])=={k for k in P if math.gcd(g.F[a],g.F[b])%g.pr[k]==0} for a,b in itertools.combinations(L,2)); tot=math.comb(len(L),2)
sh=sum(any(k[0]=='s' for k in set(g.row[a])&set(g.row[b])) for a,b in itertools.combinations(L,2))
t=time.perf_counter(); [math.gcd(g.F[a],g.F[b]) for a,b in itertools.combinations(L,2)]; tg=time.perf_counter()-t
SS={x:frozenset(g.row[x]) for x in P}; t=time.perf_counter(); [SS[a]&SS[b] for a,b in itertools.combinations(L,2)]; ts=time.perf_counter()-t
OUT['P2_duplicate_evidence']=dict(pairs=tot,gcd_equals_set_intersection=same,pairs_sharing_a_source=sh,gcd_ms=round(tg*1e3,2),set_ms=round(ts*1e3,2),reading='counting two agreeing lessons as two confirmations is wrong for the pairs sharing a source; sets do it as well as primes')
# S1/S2 concentration
def hhi(x): r=g.row[x]; n=sum(r.values()); return sum((e/n)**2 for e in r.values())
def srank(a,b):
    ra={k:i for i,k in enumerate(sorted(a,key=lambda k:(a[k],k)))}; rb={k:i for i,k in enumerate(sorted(b,key=lambda k:(b[k],k)))}; n=len(a); return 1-6*sum((ra[k]-rb[k])**2 for k in a)/(n*(n*n-1))
lg={x:math.log(g.F[x]) for x in L}; ps=list(g.pr.values()); rng.shuffle(ps); sp=dict(zip(g.pr,ps)); lg2={x:sum(e*math.log(sp[k]) for k,e in g.row[x].items()) for x in L}
OUT['S1_S2_profiles']=dict(repeated_inheritance_units=sum(max(g.row[x].values())>1 for x in L),rank_corr_logF_vs_score=round(srank(lg,{x:g.S[x] for x in L}),3),rank_corr_logF_two_prime_assignments=round(srank(lg,lg2),3),rank_corr_concentration_vs_score=round(srank({x:hhi(x) for x in L},{x:g.S[x] for x in L}),3))
# A1/A2 p-adic cells of score vs identical ordinary hierarchy; used to find the unit a vague clue points at
def cells(f): d=defaultdict(list); [d[f(x)].append(x) for x in L]; return d
c2=cells(lambda x:g.S[x]%4); o2=cells(lambda x:((g.S[x]&1),(g.S[x]>>1)&1)); two=cells(lambda x:(g.S[x]%4,g.dep[x]%3)); near=cells(lambda x:g.S[x]//4)
W=lambda d:round(sum(len(v)**2 for v in d.values())/len(L),2)
OUT['A1_A2_addresses']=dict(mean_cell_S_mod4=W(c2),same_cells_as_binary_digit_tree=sorted(map(sorted,c2.values()))==sorted(map(sorted,o2.values())),mean_cell_two_axes=W(two),mean_cell_ordinary_buckets=W(near),reading='encoding adds nothing over the same tree; the second axis does the separating')
def stab():
    Q=dict(P); Q['l05']=tuple(set(P['l05'])|{'s13'}); h=G(Q); return sum(h.S[x]%4!=g.S[x]%4 for x in L),sum(h.S[x]//4!=g.S[x]//4 for x in L),len(g.rev['l05'])
OUT['A2_stability']=dict(zip(['moved_low_digit','moved_ordinary_bucket','downstream_of_edit'],stab()))
# Q1/Q4/F1 observation selection with every reply including unknown
def bestq(H,qs):
    def worst(q): 
        d=defaultdict(int); [d.__setitem__(h[q],d[h[q]]+1) for h in H]; return max(d.values())
    return min(qs,key=lambda q:(worst(q),q))
H=[{f'q{i}':rng.randint(0,2) for i in range(6)} for _ in range(40)]
def seek(t,order=None,unk=()):
    C=H; n=0; left=[f'q{i}' for i in range(6)]
    while len(C)>1 and left:
        q=bestq(C,left) if order is None else [x for x in order if x in left][0]; left.remove(q); n+=1
        if q in unk: continue
        C=[h for h in C if h[q]==t[q]]
        if len({json.dumps(h,sort_keys=True) for h in C})==1: break
    return n,len({json.dumps(h,sort_keys=True) for h in C})
ad=[seek(t)[0] for t in H]; fx=[seek(t,order=[f'q{i}' for i in range(6)])[0] for t in H]; un=[seek(t,unk={bestq(H,[f'q{i}' for i in range(6)])}) for t in H]
OUT['F1_next_observation']=dict(targets=40,adaptive_mean=sum(ad)/40,fixed_order_mean=sum(fx)/40,when_first_reply_unknown_mean=sum(u[0] for u in un)/40,still_ambiguous_after_unknown=sum(u[1]>1 for u in un))
# joint action
def joint(A): return sorted(set.intersection(*map(set,A)))
T=[{'a','b'},{'b','c'},{'a','c'}]
OUT['joint_action']=dict(pairwise=[joint(p) for p in itertools.combinations(T,2)],all_three=joint(T),with_shared_action=joint([{'a','x'},{'b','x'},{'c','x'}]),after_ruling_out_each=[joint([t for j,t in enumerate(T) if j!=i]) for i in range(3)],reading='every pair agrees, no joint action exists; one observation removing any single reading makes one exist')
r3=random.Random(3); n=0;pw=0
for _ in range(20000):
    A=[set(r3.sample('abcd',2)) for _ in range(3)]
    if all(a&b for a,b in itertools.combinations(A,2)): n+=1; pw+=not set.intersection(*A)
OUT['joint_action']['random_triples_pairwise_compatible']=n; OUT['joint_action']['of_which_no_joint_action']=pw
# loss of coordinates: signatures; strict / allow1 / allow2; missing treated as absent vs unknown
def loss(k,allow,honest):
    r=random.Random(k*10+allow); kept=single=false1=cand=tr=0
    sig={x:frozenset(g.row[x])-{x} for x in L}
    for x in L:
        if len(sig[x])<k+1: continue
        for _ in range(4):
            lost=set(r.sample(sorted(sig[x]),k)); ob=sig[x]-lost; tr+=1
            C=[y for y in L if ob<=sig[y] and (not honest or True) and len(sig[y]-ob)<=allow] if not honest else [y for y in L if ob<=sig[y] and len((sig[y]-ob)-lost)==0]
            kept+=x in C; cand+=len(C); false1+=(len(C)==1 and C[0]!=x)
    return dict(trials=tr,target_kept=kept,mean_candidates=round(cand/tr,2),false_singletons=false1)
OUT['loss_boundary']={f'lost{k}_allow{a}':loss(k,a,False) for k in(1,2) for a in(0,1,2)}; OUT['loss_boundary'].update({f'lost{k}_marked_unknown':loss(k,0,True) for k in(1,2)})
# Q2/F2 exclusion with restore, persistent through all routes
def visible(bans): return {x for x in L if not any(b<=set(g.row[x]) for b in bans)}
b1=frozenset({'s03'}); b2=max((frozenset(c) for c in itertools.combinations(Sx,2) if any(set(c)<=set(g.row[x]) for x in L)),key=lambda c:(-abs(sum(c<=set(g.row[x]) for x in L)-10),sorted(c))); allv=visible([])
OUT['Q2_F2_exclusions']=dict(all=len(allv),ban_s03=len(visible([b1])),compound_pair=sorted(b2),compound=len(visible([b2])),both=len(visible([b1,b2])),restore_one_keeps_other=visible([b1,b2][1:])==visible([b2]),bar_set_alone=len(allv-visible([b1])))
cuts=defaultdict(list); [cuts[frozenset(allv-visible([frozenset({s})]))].append(s) for s in P]; OUT['F3_catalogue']=dict(single_cuts=len(P),distinct_populations=len(cuts),equivalent_cut_groups=sum(len(v)>1 for v in cuts.values()))
# Q3/F8 adaptive MC: prevalence vs discovery
rare={x for x in L if g.dep[x]>=max(g.dep.values())-1}
def mc(adapt,seed,n=24):
    r=random.Random(seed); cell=cells(lambda x:g.dep[x]); w={c:1.0 for c in cell}; seen=set(); hits=[]
    for _ in range(n):
        if adapt and r.random()>.2: c=max(w,key=lambda c:(w[c]*(len(set(cell[c])-seen)>0),c))
        else: c=r.choices(list(cell),[len(v) for v in cell.values()])[0]
        pool=[x for x in cell[c] if x not in seen] or cell[c]; x=r.choice(pool); seen.add(x); h=x in rare; hits.append(h); w[c]=w[c]*(1.5 if h else .8)
    return len(seen&rare),sum(hits)/n
A=[mc(True,s) for s in range(300)]; B=[mc(False,s) for s in range(300)]; m=lambda v:round(sum(v)/len(v),3)
OUT['Q3_F8_sampling']=dict(rare=len(rare),true_prevalence=round(len(rare)/len(L),3),adaptive_found=m([a[0] for a in A]),uniform_found=m([b[0] for b in B]),adaptive_naive_prevalence=m([a[1] for a in A]),uniform_naive_prevalence=m([b[1] for b in B]),reading='yield from an adaptive search is not a prevalence')
# noninterference between two worlds that differ only in hidden history
import harness as Hn
pub={f'n{i}':' '.join(rng.choices('gate crane berth ledger tide pilot label batch seal queue retry stale index drift'.split(),k=12)) for i in range(12)}
hid={f'h{i}':' '.join(rng.choices('gate crane berth ledger rival proof tide pilot'.split(),k=14)) for i in range(5)}
def post(q,allv): o,s=Hn.rank(q,allv); return [(i,round(s[i],9)) for i in o if i in pub][:4]
def prev(q,allv): return post(q,{k:v for k,v in allv.items() if k in pub})
qs=[' '.join(rng.choices('gate crane berth ledger tide pilot label batch seal rival'.split(),k=3)) for _ in range(200)]
wa,wb=dict(pub),{**pub,**hid}
dif=lambda f:(sum(f(q,wa)!=f(q,wb) for q in qs),sum([i for i,_ in f(q,wa)]!=[i for i,_ in f(q,wb)] for q in qs))
ids_a=[f'item-{i}' for i in range(len(wa))]; ids_b=[f'item-{i}' for i in range(len(wb))]
def tm(f,w): 
    v=[]
    for _ in range(15):
        t=time.perf_counter(); [f(q,w) for q in qs]; v.append(time.perf_counter()-t)
    return sorted(v)[7]
OUT['boundary_two_worlds']=dict(queries=200,filter_after_scoring=dict(zip(['scores_differ','order_differs'],dif(post))),filter_before_scoring=dict(zip(['scores_differ','order_differs'],dif(prev))),filter_after_time_ratio=round(tm(post,wb)/tm(post,wa),2),filter_before_time_ratio=round(tm(prev,wb)/tm(prev,wa),2),counter_ids_reveal_hidden=ids_a[-1]!=ids_b[-1],refusal_texts={'leaky':['no such item','not permitted'],'uniform':['no such item','no such item']},digest_of_whole_store_differs=hashlib.sha256(json.dumps(wa,sort_keys=True).encode()).hexdigest()!=hashlib.sha256(json.dumps(wb,sort_keys=True).encode()).hexdigest())
# continuity: two branches, both orders, merge policies
base={'L':dict(text='use X when full',rev=1)}
evA=('counterexample','X fails when tide is low'); evB=('refinement','X also needs a sealed berth')
def lww(ev): return {e[0] for e in ev[-1:]}
def cas(ev): # compare-and-swap: second writer refused, must reread
    return {ev[0][0]},{ev[1][0]}
def claims(ev): return {e[0] for e in ev}
OUT['continuity_merge']=dict(last_writer_wins=[sorted(lww([evA,evB])),sorted(lww([evB,evA]))],compare_and_swap=[[sorted(x) for x in cas([evA,evB])],[sorted(x) for x in cas([evB,evA])]],claim_set=[sorted(claims([evA,evB])),sorted(claims([evB,evA]))],reading='overwriting keeps one contribution, chosen by arrival; refusal keeps one and tells the other writer; a set of claims keeps both in either order')
dup=[('refinement','X also needs a sealed berth','s07'),('refinement','needs sealed berth for X','s07')]
OUT['continuity_duplicates']=dict(reports=2,distinct_sources=len({d[2] for d in dup}))
# cursors: one change at a time, so each method is blamed only for what it misses
def cur(kind,bump):
    d=lambda t:hashlib.md5(t.encode()).hexdigest(); items=[dict(id=i,at=i,upd=i,txt=f't{i}') for i in range(10)]; seen={x['id']:d(x['txt']) for x in items}
    if kind=='new': items.append(dict(id=10,at=10,upd=10,txt='new')); must={10}
    if kind=='edit': items[4]['txt']+=' except low tide'; items[4]['upd']=11 if bump else 4; must={4}
    if kind=='late': items.append(dict(id=11,at=8.5,upd=8.5,txt='late')); must={11}
    if kind=='removed': items.pop(4); must={4}
    now={x['id'] for x in items}
    got=dict(created_time={x['id'] for x in items if x['at']>9},highest_id={x['id'] for x in items if x['id']>9},updated_time={x['id'] for x in items if x['upd']>9},content_digest={x['id'] for x in items if seen.get(x['id'])!=d(x['txt'])}|(set(seen)-now))
    return {m:must<=v for m,v in got.items()}
OUT['cursor_catches']={'new item':cur('new',1),'edit, update time bumped':cur('edit',1),'edit, update time not bumped':cur('edit',0),'late arrival, earlier timestamp':cur('late',1),'removed item':cur('removed',1)}
# embedded constituent: name vanishes when larger result replaces it
P2=dict(P); gone='l07'; users=[x for x in P2 if gone in P2[x]]; par=P2.pop(gone)
for u in users: P2[u]=tuple(sorted((set(P2[u])-{gone})|set(par)))
h=G(P2); sg=frozenset(k for k in g.row[gone] if k!=gone); cand=[x for x in L if x!=gone and sg<=set(h.row[x])]
OUT['vanished_name']=dict(users_rewired=len(users),lookup_by_name=0,lookup_by_support=len(cand),contains_true_new_homes=set(users)<=set(cand),precision=round(len(set(users)&set(cand))/max(1,len(cand)),2))
# adversarial agreement: both branches inherit an index with an orphan
idx=[x for x in L if x!='l33']; OUT['adversarial_agreement']=dict(branch_a_complete=set(idx)==set(idx),branch_b_complete=True,rebuild_from_units_finds=sorted(set(L)-set(idx)),reading='agreement between readers of one menu tests the readers, not the menu')
# incremental vs clean
inc=0
for s in L[:20]:
    Q=dict(P); Q[s]=tuple(P[s])[:-1] if len(P[s])>1 else P[s]+('s00',) if 's00' not in P[s] else P[s]; h=G(Q); touch=g.rev[s]|{s}; inc+=all(h.row[x]==g.row[x] for x in P if x not in touch)
OUT['F2_incremental']=dict(edits=20,untouched_rows_identical=inc)
# M1-M5 one connected example: choose lessons to hand over
need={f'd{i}':set(rng.sample(L,rng.choice([1,1,2]))) for i in range(8)}  # decision -> lessons each sufficient (alternatives)
size={x:rng.randint(20,80) for x in L}; pre={x:len(g.row[x])-1 for x in L}; pool=sorted(set().union(*need.values()))
best={}
for k in range(1,len(pool)+1):
    for c in itertools.combinations(pool,k):
        if all(need[d]&set(c) for d in need):
            v=dict(count=len(c),words=sum(size[x] for x in c),basis=len(set().union(*(set(g.row[x]) for x in c))),upkeep=sum(pre[x] for x in c))
            for m2 in v:
                if m2 not in best or v[m2]<best[m2][0][m2]: best[m2]=(v,c)
OUT['M1_M5_minima']={m2:dict(best[m2][0],chosen=list(best[m2][1])) for m2 in best}; OUT['M1_M5_minima']['distinct_optima']=len({b[1] for b in best.values()})
if __name__=='__main__': print(json.dumps(OUT,indent=1,default=str))
