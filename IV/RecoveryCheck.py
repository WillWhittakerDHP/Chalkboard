"""Replay a failed dump read and recovery with fixed compiled inputs.
Use the checkout's incidence.py, or stage a candidate beside this file.
Use --compiled to include the workspace's compiled rows. Only temporary copies of the index change.
"""
from pathlib import Path
import json,sys,shutil,hashlib
from tempfile import TemporaryDirectory
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'CascadeMemory'/'consolidation'))
import families
# The generator hashes its sibling families.py. Stage both in temporary storage.
staging=TemporaryDirectory()
candidate=here/'incidence.py'
if not candidate.exists():
    candidate=Path(families.__file__).with_name('incidence.py')
for f in [candidate,Path(families.__file__)]:
    print(f.name,hashlib.sha256(f.read_bytes()).hexdigest())
    shutil.copyfile(f,Path(staging.name)/f.name)
sys.path.insert(0,staging.name)
import incidence as api
def make(d,missing=False,uses=True):
    d.mkdir()
    units={}
    for mod,n,value in [('Base','seed','True.intro'),('User','useSeed','seed' if uses else 'True.intro')]:
        rec=dict(name=n,module=mod,kind='theorem',own={'kind':'authored'},type={'c':['True']},value={'c':[value]})
        (d/(mod+'.jsonl')).write_text(json.dumps(rec)+'\n')
        units[mod]=dict(file=mod+'.lean',module=mod,imports=list(units),tier='research',dump=mod+'.jsonl',state='ok')
    if missing: units['Extra']=dict(file='Extra.lean',state='not built')
    (d/'INDEX.json').write_text(json.dumps(dict(units=units,foundation='fixture')))

def edge(d):
    inc=api.Incidence(d, verify=True)
    top,rows,_,_=api.project(inc)
    return [(inc.name[top[i]],inc.name[top[j]]) for i,targets in enumerate(rows) for j in targets]
def trial(r, initial):
    d=r/'dump'
    make(d)
    idx=d/'INDEX.json'
    doc=json.loads(idx.read_text())
    # finder keys include the import closure of olean hashes, before reading the rows.
    for unit,row in doc['units'].items():
        row['key']=hashlib.sha256(('unchanged '+unit).encode()).hexdigest()
    def covered(state):
        view=json.loads(json.dumps(doc))
        if not state:
            row=view['units']['Base']
            row['state']='read failed'
            del row['dump']
        idx.write_text(json.dumps(view))
    covered(initial)
    api.build(d,r/'first',kept=r/'cache')
    covered(not initial)
    api.build(d,r/'warm',kept=r/'cache')
    api.build(d,r/'clean')
    expected=edge(r/'clean')
    print('restoration' if not initial else 'withdrawal', 'clean', expected)
    assert expected==([('useSeed','seed')] if not initial else [])
    assert (r/'warm/files.json').read_bytes()==(r/'clean/files.json').read_bytes()
    print('byte equality', (r/'warm/files.json').read_bytes()==(r/'clean/files.json').read_bytes())
    try:
        print('warm',edge(r/'warm'),'complete',api.Incidence(r/'warm').about['complete'],'check',api.check(r/'warm'))
    except (KeyError,IndexError,api.Refused) as e:
        print('warm refused or unreadable',type(e).__name__,str(e))
for initial in (False,True):
    with TemporaryDirectory() as temp:
        trial(Path(temp),initial)

# Separate fault injection controls. These are not changes of coverage.
def obs(d):
    v=api.Incidence(d,verify=True)
    print(d.name, v.about['complete'], edge(d), api.check(d))
with TemporaryDirectory() as root:
    r=Path(root)
    for tag,missing,uses in [('full',False,True),('partial',True,True),('other',False,False)]:
        d=r/(tag+'dump')
        make(d,missing,uses)
        api.build(d,r/tag,kept=r/(tag+'cache'))
        obs(r/tag)
    # Only replace the partial manifest with the other issued one.
    shutil.copyfile(r/'full/manifest.json',r/'partial/manifest.json')
    try:
        obs(r/'partial')
        raise AssertionError('accepted swapped manifest')
    except api.Refused as e:
        print('manifest refused',str(e)[:180])
    def saved_user(tag):
        return next(f for f in (r/(tag+'cache')).iterdir() if json.loads(f.read_text())['record']['unit']=='User')
    shutil.copyfile(saved_user('other'),saved_user('full'))
    api.build(r/'fulldump',r/'warm',kept=r/'fullcache')
    obs(r/'warm')
    assert edge(r/'warm') == [('useSeed','seed')]

def with_compiled_rows():
    """Keep the successful compiled units. Simulate failure, then recovery, of one read."""
    import finder
    from collections import Counter
    index = finder.DUMP / 'INDEX.json'
    print('dump index sha256',hashlib.sha256(index.read_bytes()).hexdigest())
    doc=json.loads(index.read_bytes())
    units={k:row for k,row in doc['units'].items() if row['state']=='ok'}
    doc['units']=units
    for row in units.values():
        row['dump']=str((finder.DUMP / row['dump']).resolve())
        assert row['key']
    imports=Counter(target for row in units.values() for target in row.get('imports',[]) if target in units)
    lost=max(sorted(imports),key=imports.get)
    print('simulated read failure',lost,'direct importers',imports[lost],'units selected',len(units))
    with TemporaryDirectory() as temp:
        r=Path(temp)
        idx=r/'INDEX.json'
        good=json.dumps(doc)
        units[lost]['state']='read failed'
        del units[lost]['dump']
        idx.write_text(json.dumps(doc))
        api.build(r,r/'partial',kept=r/'kept')
        idx.write_text(good)
        api.build(r,r/'recovered',kept=r/'kept')
        api.build(r,r/'clean')
        def project(d):
            a=api.Incidence(d,verify=True)
            top,rows,_,_=api.project(a)
            print(d.name,'complete within selection',a.about['complete'],'check',api.check(d)[:2])
            return {(top[i],top[j],bits) for i,row in enumerate(rows) for j,bits in row.items()},a
        fresh,a=project(r/'clean')
        warm,b=project(r/'recovered')
        assert a.name==b.name and a.units==b.units
        print('typed pairs: clean',len(fresh),'recovered',len(warm),'lost',len(fresh-warm),'added',len(warm-fresh))
        print('sample lost',[(a.name[i],a.name[j],bits) for i,j,bits in sorted(fresh-warm)[:3]])
        assert fresh==warm and (r/'clean/files.json').read_bytes()==(r/'recovered/files.json').read_bytes()
        print('file equality',(r/'clean/files.json').read_bytes()==(r/'recovered/files.json').read_bytes())

if '--compiled' in sys.argv:
    with_compiled_rows()

staging.cleanup()
