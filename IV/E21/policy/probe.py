"""Synthetic E21 policy CLI tests. No external processes."""
from pathlib import Path
from contextlib import redirect_stdout
from tempfile import TemporaryDirectory
from io import StringIO
from types import SimpleNamespace
from unittest.mock import patch
import json, hashlib, sys, shutil
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H))
from IV import CopyControls as C, DumpControls as D
P,I=C.policy,C.incidence
sys.modules['population']=SimpleNamespace(DUMP=H/'unused')
import facts as F
for f in [P,I,F]:
    path=Path(f.__file__)
    assert path.is_relative_to(H/'CascadeMemory'/'consolidation')

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def read(p):return json.loads(p.read_text())
def write(p,d):p.write_text(json.dumps(d))
def file(h):return h/'facts/facts.jsonl'
def meta(h):return h/'facts/FACTS.json'
def idx(h):return h/'dump/INDEX.json'
def manifest(h):return h/'incidence/manifest.json'

def build(h,target,keyed):
    C.make(h,target)
    if keyed:
        d=read(idx(h))
        d['units']['B']['key']=sha(h/'dump/B.jsonl')
        write(idx(h),d)
    with patch.object(F,'lean_status',return_value=({},{})):
        m=F.build(h/'facts',h/'dump',log=lambda *_:None)
    I.build(h/'dump',h/'incidence',log=lambda *_:None)
    assert not I.check(h/'incidence')
    assert m==read(meta(h)) and m['files']['facts.jsonl']==sha(file(h))
    assert m['dump']['index']==sha(idx(h))==read(manifest(h))['inputs']['index']
    dig={r['name']:r['digests']['closure'] for r in map(json.loads,file(h).read_text().splitlines())}
    assert dig[target]==dig['F']!=dig['K' if target=='L' else 'L']

def ask(h,mode='dir',explicit=None,copies=True,extra=(),entries=('E',)):
    args=[*entries,'--ban','F',*extra]
    if mode!='default':args+=['--'+mode,str(h/('dump' if mode=='dump' else 'incidence'))]
    if copies:args+=['--copies']
    if explicit:args+=['--facts',str(explicit)]
    buf=StringIO()
    with patch.object(P,'EDITION',h/'incidence'),patch.object(I,'EDITION',h/'incidence'),redirect_stdout(buf):
        try:P.main(args)
        except I.Refused as err:
            assert not buf.getvalue()
            for text,code in [('is not there','absent'),('two compilations','edition'),('is not the file','changed'),
                              ('another compilation','cross'),('which compilation','unstamped'),('does not say which','legacy-inc'),
                              ('needs the content digests','no-digests')]:
                if text in str(err):return 'input/'+code
            raise
    doc=json.loads(buf.getvalue())
    assert doc['complete'] and not doc['why_not']
    result=','.join(r['verdict'] for r in doc['entries'])
    if any('no content was read' in s for s in doc['not_checked']):result+='/ignored'
    if any('rests_on_the_content_of_something_banned_under_another_name' in r for r in doc['entries']):result+='/twin'
    return result

def row(label,h,want):
    got=[ask(h,mode,path,cp) for mode,path in [('dir',None),('dir',file(h)),('dump',None),('dump',file(h))] for cp in (True,False)]
    print(label,' | '.join(got),sep=' | ')
    assert got==want,(label,want,got)

def matrix(a,b):
    print('Columns: implicit edition | explicit edition | implicit dump | explicit dump. Each pair: copies on then off.')
    normal=['refused','admitted/twin']
    missing=['input/no-digests','admitted']
    def skip(code):return ['input/'+code,'admitted/ignored']
    for tag in ['matching','missing','legacy','crossed','altered','missing F','old incidence','old incidence crossed','legacy swapped','legacy stale hash','empty']:
        h=root/tag
        shutil.copytree(a,h,ignore=shutil.ignore_patterns('kept'))
        want=normal*4
        if tag=='missing':
            file(h).unlink()
            want=(missing+['input/absent']*2)*2
        if tag.startswith('legacy'):
            if tag!='legacy':file(h).write_bytes(file(b).read_bytes())
            if tag=='legacy stale hash':
                m=read(meta(h));del m['dump'];write(meta(h),m)
                assert m['files']['facts.jsonl']!=sha(file(h))
            else:meta(h).unlink()
            want=(normal if tag=='legacy' else ['admitted']*2)+skip('unstamped')*3
        if tag in ['crossed','old incidence crossed']:
            for f in (file,meta):f(h).write_bytes(f(b).read_bytes())
            want=['input/edition']*2+skip('cross')*3
        if tag=='altered':
            file(h).write_bytes(file(b).read_bytes())
            want=['input/edition']*2+skip('changed')*3
        if tag in ('missing F','empty'):
            file(h).write_bytes((h/'facts/omit-F.jsonl').read_bytes() if tag=='missing F' else b'')
            m=read(meta(h));m['files']['facts.jsonl']=sha(file(h));write(meta(h),m)
            want=(['unknown','admitted'] if tag=='missing F' else missing)*4
        if tag.startswith('old incidence'):
            m=read(manifest(h));del m['inputs']['index'];write(manifest(h),m)
            p=h/'incidence/files.json';j=read(p);j['files']['manifest.json']=[manifest(h).stat().st_size,sha(manifest(h))];write(p,j)
            assert not I.check(h/'incidence')
            want=(normal if tag=='old incidence' else ['admitted']*2)+skip('legacy-inc')+want[4:]
        row(tag,h,want)

def switches(a,b,keyed):
    for x,y in [(a,b),(b,a)]:
        assert C.switch(root,x,y)==C.read(x,'E')
        assert D.read(x,'E')[1]=={'E':'refused'}
        try:res=D.switch(root,x,y)[1]['E']
        except I.Refused as e:
            assert 'another compilation' in str(e)
            res='input/cross'
        cross=ask(x,explicit=file(y))
        assert cross==res==('input/cross' if keyed else 'admitted')
        h=root/('swap-'+x.name)
        shutil.copytree(x,h)
        for f in (file,meta):f(h).write_bytes(f(y).read_bytes())
        implicit=ask(h)
        assert implicit==('input/edition' if keyed else 'admitted')
        print(x.name,'->',y.name,'edition switch refused, dump switch',res,'explicit crossed',cross,'implicit edition crossed',implicit)

def later(first,second):
    link=root/'late'
    def point(h):
        tmp=root/'next'
        tmp.symlink_to(h,target_is_directory=True)
        tmp.replace(link)
    original=P.of_one_compilation
    def checked(path,about):
        result=original(path,about)
        assert result==(True,None)
        point(second)
        return result
    for mode,explicit,want in [('dir',False,'refused'),('default',False,'refused'),('dump',False,'admitted'),('dir',True,'admitted')]:
        point(first)
        with patch.object(P,'of_one_compilation',checked):
            got=ask(link,mode,file(link) if explicit else None)
        assert link.resolve()==second and got==want
        print('Distinct indexes, switch after successful check',first.name,mode,'explicit' if explicit else 'implicit',got)

def controls(a):
    # Attest the original omitted-fact variants without modifying the originals.
    m=read(meta(a))
    for key in ['L','F']:
        p=a/'facts'/('omit-'+key+'.jsonl')
        m['files'][p.name]=sha(p)
        write(meta(a),m)
        assert C.read(a,'L','E',omit=key)[1]==D.read(a,'L','E',omit=key)[1]=={'L':'unknown','E':'unknown'}
        h=root/('duplicate-'+key)
        C.make(h,'L',key)
        with patch.object(F,'lean_status',return_value=({},{})):
            F.build(h/'facts',h/'dump',log=lambda *_:None)
        assert C.read(h,'E')[1]==D.read(h,'E')[1]=={'E':'refused'}
    print('Attested omitted L/F for both readers: L,E unknown. Unrelated duplicate L/F: refused.')

def overlay(first, second):
    # Stub only the local compilation steps. Exercise real under(), EDITION.json, over(), facts and audit().
    build = None
    for home in (first, second):
        (home/'EDITION.json').write_text(json.dumps({'foundation': 'base-'+home.name,
                                                     'foundation_build': 'build-'+home.name}))
    def stage(*args, dump, **kwargs):
        dump.mkdir()
        unit = dict(module='Top', file='Top.lean', tier='research', imports=[], state='ok', dump='Top.jsonl')
        (dump/'INDEX.json').write_text(json.dumps({'units': {'Top': unit}, 'foundation':build}))
        decl = dict(name='X', module='Top', kind='definition', type={'c': [],'d':'T'}, value={'c':['E'],'d':'ref'})
        (dump/'Top.jsonl').write_text(json.dumps(decl)+'\n')
    finder = SimpleNamespace(lean_setup=lambda: ({}, [], {'lean':'stub','build_id':build,'kind':'stub'}, None),
                             build_tool=lambda *_: (None, None), read_units=stage)
    existing = SimpleNamespace(closure=lambda files: (files, []), elaborated=lambda *_: ({}, []))
    with (patch.dict(sys.modules, existing=existing, finder=finder),
          patch.object(P.tree, 'DATA', first.parent / 'scratch')):
        def check(*args,**kw):return ask(first,*args,extra=('--file','Top.lean',*kw.pop('add',())),entries=('X','E'),**kw)
        assert check()==check(explicit=file(first))=='refused,refused'
        assert check(explicit=file(second))=='input/cross'
        assert check(explicit=file(second),copies=False)=='admitted,admitted/ignored'
        print('--file matching X,E refused; crossed explicit input/cross; without copies both admitted/ignored')
        for mode,kind in [('dir','str'),('default','NoneType')]:
            try:answer=check(mode,add=('--dump',str(second/'dump')))
            except AttributeError as e:
                assert str(e)==f"'{kind}' object has no attribute 'parent'"
                print('--file --dump',mode,'AttributeError',e)
            else:raise AssertionError(answer)

with TemporaryDirectory(dir=H) as td:
    root=Path(td)
    for keyed in [False,True]:
        prefix='key-' if keyed else 'plain-'
        a,b=[root/(prefix+name) for name in ('left','right')]
        build(a,'L',keyed);build(b,'K',keyed)
        assert (sha(idx(a))!=sha(idx(b)))==keyed
        assert read(manifest(a))['inputs']['dump']!=read(manifest(b))['inputs']['dump']
        print('INDEX SHA256',sha(idx(a)),sha(idx(b)))
        switches(a,b,keyed)
    controls(a)
    later(a,b)
    later(b,a)
    matrix(a,b)
    overlay(a,b)
    print('All observations reproduced.')
