"""Real declarations and digests of three states of one corpus module: as it is, with its definition changed, and with the theorem gone."""
import json,os,pathlib,subprocess,sys
R=str(pathlib.Path(__file__).resolve().parents[1]/'CascadeMemory/consolidation'); sys.path.insert(0,R)
import finder, facts, resolver
from concurrent.futures import ThreadPoolExecutor as T
base=pathlib.Path(R).parent/'Inquiry/WarrantedDates/Warranted.lean'; text=base.read_text()
D="def warranted (H : Set Η) (C : Η → T → Prop) : Set T := {t | ∀ h ∈ H, C h t}"
assert D in text
i,j=text.index("theorem ordConnected_of_blocks"),text.index("end Cascade.Inquiry.WarrantedDates")
head=text[:i]                                   # the definition, its two first theorems; nothing else of the file is needed
ends="\nend Cascade.Inquiry.WarrantedDates\n"
now=head+ends
changed=now.replace(D,"def warranted (H : Set Η) (C : Η → T → Prop) : Set T := {t | ∀ h ∈ H, ∀ h' ∈ H, C h t ∧ C h' t}")
a,b=changed.index("theorem warranted_eq_biInter"),changed.index("theorem warranted_anti")
changed=changed[:a]+changed[b:]
changed=changed.replace("fun _ ht h hh => ht h (hH hh)","fun _ ht h hh h' hh' => ht h (hH hh) h' (hH hh')")
gone=now[:now.index("theorem warranted_anti")]+ends
lean,paths,fnd,_=finder.lean_setup(); exe,key=finder.build_tool(lean,fnd); work=pathlib.Path(os.environ['TRACE'])/'lean'
def go(x):
    n,s=x; src,out=work/n/'src',work/n/'olean'; rel='CascadeMemory/Inquiry/WarrantedDates/Warranted.lean'; mp=rel[:-5]
    (src/rel).parent.mkdir(parents=True,exist_ok=True); (src/rel).write_text(s); o=out/(mp+'.olean'); o.parent.mkdir(parents=True,exist_ok=True)
    env=dict(lean,LEAN_PATH=os.pathsep.join([str(out),*paths]))
    p=subprocess.run(['lean',f'--root={src}','-o',str(o),str(src/rel)],env=env,capture_output=True,text=True); assert p.returncode==0,(n,p.stdout)
    finder.read_units([{"id":"research:"+mp,"tier":"research","modpath":mp,"module":mp.replace('/','.'),"olean":str(o),"file":rel,"state":"ok","key":s}],env,exe,key,{"lean":fnd["lean"],"foundation":fnd["build_id"]},dump=work/n/'dump',jobs=1,say=lambda m:None)
    facts.build(work/n/'facts',work/n/'dump',env=env,log=lambda *a:None); resolver.build(work/n/'facts',work/n/'resolver.json')
    return n,{r['name']:r['digests'] for r in map(json.loads,open(work/n/'facts/facts.jsonl'))}
with T(3) as t: got=dict(t.map(go,(("now",now),("changed",changed),("gone",gone))))
print(json.dumps({"foundation":fnd["build_id"],"lean":fnd["lean"],**got},indent=1))
