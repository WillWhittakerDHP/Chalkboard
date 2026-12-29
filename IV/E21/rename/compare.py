"""Compare the four namespace migration sources with expected lexical edits only."""
from pathlib import Path
import hashlib, re, sys
before,after=map(Path,sys.argv[1:])
old='Cascade.Assembly.Reconstruction'
new='Cascade.Agreement.Rejoining.Reconstruction.Fibre'
folder=Path('CascadeMemory/Agreement/Rejoining')
names=[]
for stem in ('Reconstruction','RealizablePart','CutFamilies','ListedReconstruction'):
    f=folder/(stem+'.lean')
    src=(before/f).read_text()
    want=src
    if stem in ('Reconstruction','RealizablePart'):
        chunk=src.split('namespace '+old+'\n')[1].split('end '+old)[0]
        names+=re.findall(r'^(?:inductive|def|lemma|theorem) (\w+)',chunk,re.M)
        want=want.replace(old,new).replace('Set.ext_iff, join,','Set.ext_iff, Assembly.join,')
    elif stem=='CutFamilies':
        want=want.replace('open Cascade.Assembly '+old,'open Cascade.Assembly Reconstruction.Fibre')
    else:
        want=want.replace('open '+old,'open Fibre')
    actual=(after/f).read_text()
    assert src!=actual and want==actual
    print(f,hashlib.sha256(actual.encode()).hexdigest())
print(len(names),names)
assert len(names)==14
