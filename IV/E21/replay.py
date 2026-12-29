"""Run a set of synthetic tests in a temporary copy with a pinned source tree.
Usage python3 -IB replay.py gateway|policy|landing PATH_TO_LOCAL_CHECKOUT
"""
import argparse,hashlib,shutil,subprocess,sys,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('variant',choices=['gateway','policy','landing'])
p.add_argument('checkout',type=Path)
args=p.parse_args()
if not __debug__:sys.exit('Assertions required')
root=Path(__file__).resolve().parent
src=args.checkout.resolve()
lib=Path('CascadeMemory/consolidation')
cs=Path('CascadeServer')
gw=cs/'gateway/cascade_gateway'

def readhashes(path):
    return [(sha,Path(name)) for sha,name in (line.split() for line in path.read_text().splitlines())]

def stage(rel,out,digest):
    source=src/rel
    if hashlib.sha256(source.read_bytes()).hexdigest()!=digest:
        sys.exit(f'Wrong source bytes for {rel}')
    out.parent.mkdir(exist_ok=True,parents=True)
    shutil.copyfile(source,out)

with tempfile.TemporaryDirectory(prefix='jc34-local-') as tmp:
    d=Path(tmp)/args.variant
    shutil.copytree(root/args.variant,d)
    def run(*cmd,at=d):
        subprocess.run(cmd,cwd=at,check=True,timeout=90)
    if args.variant=='gateway':
        e=d/'edition'
        for sha,f in readhashes(e/'inputs.sha256'):
            if f.is_relative_to(cs):stage(f,e/f,sha)
            elif f.parent.name=='candidate':stage(lib/f.name,e/f,sha)
        shutil.copytree(e/cs,e/'remedy'/cs)
        for sha,f in readhashes(d/'words/SHA256SUMS'):
            stage(gw/f.name,d/'words'/f,sha)
        for script in ('BoundCheck.py','CompareStamp.py'):
            run(sys.executable,'-IB',script,str(e/cs),'--check')
        run(sys.executable,'-ISB','check_e21.py',at=d/'words')
        run('sh','replay.sh',at=e)
    elif args.variant=='policy':
        for sha,f in readhashes(root/'source.sha256'):
            if f.is_relative_to(lib):stage(f,d/f,sha)
        run(sys.executable,'-IB','IV/Provenance.py')
        run(sys.executable,'-IB','probe.py')
        run(sys.executable,'-B',str(lib/'tests/policy_test.py'))
    else:
        for sha,f in readhashes(root/'source.sha256'):
            if f.name in ('cascade-github','cascade-land','landing_test.py'):stage(f,d/f,sha)
        shutil.copyfile(d/'Compound.py',d/cs/'tests/Compound.py')
        run(sys.executable,'-IB',str(cs/'tests/Compound.py'))
        local=d/cs/'tests/local_landing.py'
        local.write_text(local.with_name('landing_test.py').read_text().replace('dir="/var/tmp"','dir="/tmp"'))
        tests=['an_answer_behind_the_move_it_follows','lands_exactly_the_checked_commit',
               'a_lost_answer_is_settled_by_looking','github_falling_silent_after_the_move',
               'main_moving_between_the_look_and_the_move','a_stale_main_is_refused',
               'a_repeated_call_after_success_is_harmless']
        run(sys.executable,'-IB',str(local),*['Landing.test_'+t for t in tests])
