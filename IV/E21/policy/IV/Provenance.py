"""Replay a change of edition between checking a facts file and reading its rows."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib, json
from unittest.mock import patch
from contextlib import redirect_stdout, redirect_stderr
from io import StringIO
import sys
sys.path.insert(0,str(Path(__file__).parent.resolve()))
import CopyControls as C
P=C.policy

def make(root,name):
    home=root/name
    C.make(home, name)
    idx=home/'dump/INDEX.json'
    doc=json.loads(idx.read_bytes())
    doc['units']['B']['key']=P.tree.file_sha(home/'dump/B.jsonl')
    P.tree.write_json(idx,doc)
    C.incidence.build(home/'dump',home/'incidence',log=lambda *_:None)
    path=home/'facts/facts.jsonl'
    P.tree.write_json(home/'facts/FACTS.json',dict(dump=dict(index=P.tree.file_sha(idx)),files={path.name:P.tree.file_sha(path)}))
    return home

def run(a,b,mode,flip):
    root=a.parent
    current=root/'current'
    def serve(h):
        new=root/'temp'
        new.symlink_to(h)
        new.replace(current)
    serve(a)
    args=['E','--ban','F','--copies']
    if mode=='dump': args+=['--dump',str(current/'dump')]
    elif mode=='dir': args+=['--dir',str(current/'incidence')]
    else:args+=['--dir',str(a/'incidence'),'--facts',str(current/'facts/facts.jsonl')]
    original=P.of_one_compilation
    hits=[]
    def after(*params):
        valid=original(*params)
        hits.append(valid[0])
        if flip=='after':serve(b)
        return valid
    if flip=='before' and mode=='explicit':serve(b)
    msg=StringIO()
    with patch.object(P,'of_one_compilation',after),redirect_stdout(msg),redirect_stderr(msg):
        try: P.main(args)
        except SystemExit as e:
            assert 'another compilation' in str(e) or 'another compilation' in msg.getvalue()
            return 'input refused'
    assert hits==[True]
    return json.loads(msg.getvalue())['entries'][0]['verdict']

with TemporaryDirectory() as home:
    l,r=[make(Path(home),name) for name in ['L','K']]
    for a,b in ((l,r),(r,l)):
        assert run(a,b,'explicit','before')=='input refused'
        for mode in ('dir','dump','explicit'):
            stable=run(a,b,mode,'stable')
            assert stable=='refused'
            after=run(a,b,mode,'after')
            print(a.name,mode,'stationary',stable,'switch after successful compilation check',after)
