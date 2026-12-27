import sys,json,collections,time
sys.path.insert(0,'/home/user/Cascade-Development-Environment/CascadeMemory/consolidation'); import compare as C
t=time.time(); a=C.load_facts('/root/cand/dump-adopted',{"revision":"1.0.1"}); b=C.load_facts('/root/cand/dump-candidate',{"revision":"1.1.0-rc.1"})
r=C.compare(a,b); f=r['finding']; print(json.dumps({"execution":r['execution'],"classes":f['classes'],"version":f['version'],"coverage":{k:v for k,v in r['coverage'].items() if k!='exclusions'},"additions":f.get('additions') if len(json.dumps(f.get('additions') or 0))<800 else 'many',"finding keys":list(f)},indent=1)[:3500])
json.dump({k:v for k,v in r.items() if k!='_internal'},open('/root/cand/comparison.json','w'))
da,db=[{(d['module'],d['name']) for d in x.decls} for x in (a,b)]; print('1.0.1',len(da),'candidate',len(db),'missing',len(da-db),'added',len(db-da),'added outside CascadeMemory',collections.Counter(m for m,_ in db-da if not m.startswith('CascadeMemory')))
names=collections.defaultdict(list); 
for d in b.decls: names[d['name']].append(d)
two={n:v for n,v in names.items() if len(v)>1}; print('names',len(names),'in more than one module',len(two),'authored',[n for n,v in two.items() if any(x.get('own')=='authored' for x in v)][:5],'differing',[n for n,v in two.items() if len({(x.get('td'),x.get('vd')) for x in v})>1][:5])
mods={d['module'] for d in b.decls}; print('modules',len(mods),'failures',len(b.failures)); print('axioms',collections.Counter(str(d.get('axioms')) for d in b.decls).most_common(9)); print(round(time.time()-t))
