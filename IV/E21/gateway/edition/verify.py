"""Check that stored outputs differ only where expected and that all non-remedy sources match."""
from pathlib import Path
import json
root=Path(__file__).resolve().parent
def pair(name):
    return tuple(json.loads((root/tree/(name+'.json')).read_text()) for tree in ('baseline','remedy'))
def correct(obj):
    p=obj['prospective']
    assert p['revision']=='1'*40 and p['label']=='r+dev.'+'1'*12
    p.update(revision='2'*40,label='r+dev.'+'2'*12)
for src in sorted((root/'CascadeServer').rglob('*')):
    if src.is_file():
        b=root/'remedy'/src.relative_to(root)
        assert (b.read_bytes()!=src.read_bytes())==(src.name in ('identity.py','questions.py'))
for name in ('switches','rotations','release_hit','controls'):
    a,b=pair(name)
    assert a==b,name
    print(name,'unchanged')
a,b=pair('rename')
for row in [a['warm']['changes'],a['cold']['changes'],a['during']['changes']['after'],a['unpaged_after']]:
    correct(row)
assert a==b
a,b=pair('pins')
moved=0
for row in a['shared']:
    if row['route']=='changes' and row['body'][0]!=row['stamp']['revision']:
        row['body'][0]=row['stamp']['revision']
        moved+=1
assert moved==5 and a==b
print('rename and pins differ only in prospective revision or label')
a,b=pair('examples')
for key in ('shared_pin','warm','cold'):
    correct(a['same_key'][key])
r=a['retirement']['changes']
assert len(r['during']['changes'])==3 and r['during']['changed_in_the_adopted_release']==[]
assert len(r['before']['changes'])==1 and r['before']['changed_in_the_adopted_release']==['old']
r['during']={**r['before'],'from':r['during']['from']}
assert a==b
print('retired changes now matches entire original body, retains original noncurrent stamp')
