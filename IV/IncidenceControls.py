"""Compare an independent projection with the raw incidence candidate.
Run from an IV workspace with candidate incidence.py staged beside this file.
"""
from pathlib import Path
import sys, tempfile, json, shutil, hashlib, importlib
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import iv_graph as v
import tree, finder, families
def as_rows(inc):
    top,out,outside,left=api.project(inc)
    names=[inc.name[t] for t in top]
    return {n:{names[j]:b for j,b in edges.items()} for n,edges in zip(names,out)},left
def control(dump):
    # Same independent raw projection, now fold sources as well as targets.
    return v.project(*v.raw(dump),False,cross_unit=True)
with tempfile.TemporaryDirectory() as tmp:
    temp=Path(tmp)
    for f in [here/'incidence.py',Path(families.__file__)]:
        print(f.name,tree.file_sha(f))
        shutil.copyfile(f,temp/f.name)
    sys.path.insert(0,str(temp))
    api=importlib.import_module('incidence')
    d=finder.DUMP
    if not (d/'INDEX.json').exists():
        print('NO DUMP')
        raise SystemExit(2)
    print('raw index',tree.file_sha(d/'INDEX.json'))
    before=control(d)
    kept=temp/'kept'
    for n,cache in [('cold',kept),('warm',kept),('clean',None)]:
        api.build(d,temp/n,kept=cache)
        assert not api.check(temp/n)
    assert all((temp/'cold/files.json').read_bytes()==(temp/n/'files.json').read_bytes() for n in ('warm','clean'))
    after,unowned=as_rows(api.Incidence(temp/'warm'))
    print('agreement',len(before),len(after),sum(map(len,after.values())),unowned,v.digest(after))
    print('disagreement',[(i,before[i],after.get(i)) for i in before if before[i]!=after.get(i)][:1])
    assert before==after
    home=Path('/lab/corpus/current').resolve()
    print('served',home,(home/'incidence').exists())
    if (home/'incidence').exists():
        at=api.Incidence(home/'incidence')
        new,unowned=as_rows(at)
        old=v.project(*v.packed(home),True)
        assert new.keys()==old.keys()
        diff=[(i,j,b,old[i].get(j)) for i in new for j,b in new[i].items() if b!=old[i].get(j)]
        print('served diff',len(diff),'row target differences',sum(len(new[i].keys()^old[i].keys()) for i in old),'unowned',unowned,'sample',sorted(diff)[:2])
