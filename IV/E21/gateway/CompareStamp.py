"""Check revision stamps when a refresh renames the same corpus edition.

    python3 -IB CompareStamp.py /path/to/CascadeServer [--check]

Linux, standard library only. The checkout supplies name_revision and the
gateway readers. All data is temporary. Ancestry and release metadata are
stubbed. The direct, warm and cold reads should agree after the rename.
No Git command, service or checkout write. --check exits 1 on stale stamps.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import runpy
from subprocess import CalledProcessError
import sys
from tempfile import TemporaryDirectory
from types import ModuleType, SimpleNamespace
from unittest.mock import patch

OLD, NEW = '1' * 40, '2' * 40
KEY, NAME = 'corpus--B--fixture', 'Cascade.Pan.Yarrow'


def fixture(root, edition, facts):
    home = root / 'editions' / KEY
    data = home / 'facts'
    data.mkdir(parents=True)
    (root / 'current').symlink_to(home)
    (root / 'wanted.json').write_text(json.dumps(dict(key=KEY)))
    (home / 'EDITION.json').write_text(json.dumps(dict(schema=edition.SCHEMA, revision=OLD, foundation_build='B')))
    row = dict(name=NAME, kind='definition', tier='research', module='CascadeMemory.Pan.Basic',
               file='CascadeMemory/Pan/Basic.lean', line=1, refs=dict(statement=[], proof=[]),
               digests=dict(statement='a'*32, closure='b'*32))
    files = {'facts.jsonl': json.dumps(row)+'\n', 'wanted.json': '{}'}
    for name, text in files.items():
        (data / name).write_text(text)
    hashes = {k: sha256(v.encode()).hexdigest() for k, v in files.items()}
    (data / 'FACTS.json').write_text(json.dumps(dict(schema=facts.SCHEMA, files=hashes)))
    (home / 'comparison').mkdir()
    (home / 'comparison/edition.json').write_text(json.dumps(dict(edition='r', revision=OLD, added=[NAME])))


def run(server, root):
    # Import just the real readers, without initializing the gateway application.
    pkg = ModuleType('readers')
    pkg.__path__ = [str(server / 'gateway/cascade_gateway')]
    pkg.core = SimpleNamespace(STATE=root, versions=lambda: {'cascade': {
        'active_release': 'r', 'releases': {'r': {'source': 'fixture'}}}})
    sys.modules['readers'] = pkg
    import asyncio
    pkg.research = SimpleNamespace(is_phase_c=lambda _:False)
    from readers import edition, facts, identity, orientation, words, trials
    def read_under(tool, fn):
        asyncio.run(enter(tool, fn))
    async def enter(tool, fn):
        await trials.gate(tool, {'commission':'CE-592'})
        try:
            fn()
        finally:
            edition.SNAP.set(None)
    def statuses():
        v=identity.changes()
        print('changes: from',v['from']['revision'][:8], 'prospective',v['prospective']['revision'][:8],v['prospective']['label'],'current',v['from']['current'])

    print('facts.py', sha256(Path(facts.__file__).read_bytes()).hexdigest())
    fixture(root, edition, facts)
    rename = runpy.run_path(str(server / 'sbin/cascade-corpus-refresh'))['name_revision']

    def observe(label, expected):
        read_under("get_active_foundation", statuses)
        stamps = {'direct': edition.stamp(), 'declaration': orientation.declaration(NAME)['from'],
                  'words': words.search('yarrow')['population'], 'changes': identity.changes()['from']}
        assert stamps['direct']['revision'] == expected
        assert all(s['edition'] == KEY and s['current'] for s in stamps.values())
        print(label, ' '.join(f"{k}={v['revision'][:8]}" for k, v in stamps.items()), 'current=true')
        return [k for k, v in stamps.items() if v['revision'] != expected]

    assert not observe('before', OLD)

    # Same corpus inputs on another branch. Only the ancestry test fails.
    def nonancestor(*args):
        assert args == ('merge-base', '--is-ancestor', OLD, NEW)
        raise CalledProcessError(1, args)

    with patch.dict(rename.__globals__, CORPUS=root, git=nonancestor):
        rename(KEY, NEW)
    failures = observe('warm  ', NEW)
    facts._CACHE.clear()
    assert not observe('cold  ', NEW)
    return failures


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('server', type=Path, help='local CascadeServer directory')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        parser.error('run without -O so that fixture checks are enabled')
    sys.dont_write_bytecode = True
    with TemporaryDirectory() as tmp, patch.dict(os.environ, CASCADE_ROOT=tmp, CASCADE_CORPUS_DIR=tmp):
        failed = run(args.server.resolve(), Path(tmp).resolve())
    print('disagreements', failed)
    if args.check and failed:
        raise SystemExit(1)
