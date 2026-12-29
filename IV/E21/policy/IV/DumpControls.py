"""Probe policy --copies on synthetic units and a change of the current edition.

Run this file from the checkout root. No published files are touched. Compare
the verdict with each stable edition, with one unrelated duplicate, and with
one missing comparison. Use --check to require all expected results.
"""
from contextlib import redirect_stdout
from io import StringIO
import hashlib
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
from unittest.mock import patch

src = Path(__file__).resolve().parents[1] / 'CascadeMemory' / 'consolidation'
sys.path.insert(0, str(src))
import families
import incidence
import policy


def make(home, target, duplicate=None):
    dump = home / 'dump'
    dump.mkdir(parents=True)
    # F and exactly the declaration reached by E have the same body.
    cases = {'B': [('F', 'red', []), ('L', 'red' if target == 'L' else 'blue', []),
                   ('K', 'red' if target == 'K' else 'blue', []), ('E', 'ref', [target])]}
    if duplicate:
        cases['A'] = [(duplicate, 'green', [])]
    units = {}
    for mod, declarations in cases.items():
        units[mod] = dict(file=mod+'.lean', module=mod, tier='research',
                          imports=[], state='ok', dump=mod+'.jsonl')
        rows = [dict(name=n, module=mod, kind='definition', type={'c': [], 'd': 'T'},
                     value={'c': refs, 'd': body}) for n, body, refs in declarations]
        (dump / (mod+'.jsonl')).write_text(''.join(json.dumps(v)+'\n' for v in rows))
    (dump / 'INDEX.json').write_text(json.dumps(dict(units=units)))
    pop = families.Analysis(dump)
    facts = [dict(name=r['name'], module=r['module'], file=pop.pop.file[r['unit']],
                  digests=dict(closure=pop.B.dig[r['i']]))
             for r in pop.pop.decls if pop.top(r)]
    facts.sort(key=lambda x: (x['name'], x['file']))
    (home / 'facts').mkdir()
    for omit in (None, 'F', 'L'):
        path = 'facts.jsonl' if not omit else 'omit-'+omit+'.jsonl'
        (home / 'facts' / path).write_text(''.join(json.dumps(r)+'\n' for r in facts if r['name'] != omit))
    incidence.build(dump, home / 'incidence', log=lambda *_: None)
    assert not incidence.check(home / 'incidence')


def read(home, *entries, omit=None):
    args = [*entries, '--dump', str(home / 'dump'), '--ban', 'F', '--copies']
    if omit:
        args += ['--facts', str(home / 'facts' / ('omit-'+omit+'.jsonl'))]
    out = StringIO()
    with redirect_stdout(out):
        policy.main(args)
    doc = json.loads(out.getvalue())
    assert doc['complete']
    return str(doc.get('of')), {row['entry']: row['verdict'] for row in doc['entries']}


def switch(root, first, second):
    live = root / 'current'
    # Change only the link between loading the incidence and reading facts.
    def point(at):
        new = root / 'next'
        new.symlink_to(at, target_is_directory=True)
        new.replace(live)
    point(first)
    original = incidence.Incidence.__init__
    flipped = False

    def read_then_flip(self, *args, **kwargs):
        nonlocal flipped
        original(self, *args, **kwargs)
        if not flipped:
            point(second)
            flipped = True

    with patch.object(incidence.Incidence, '__init__', read_then_flip):
        result = read(live, 'E')
    assert flipped
    return result


def main():
    print('policy.py', hashlib.sha256(Path(policy.__file__).read_bytes()).hexdigest())
    failures = []
    def compare(label, got, want):
        print(label, got, 'expected', want)
        if got != want:
            failures.append(label)
    with TemporaryDirectory() as t:
        root = Path(t)
        a, b = root / 'left', root / 'right'
        make(a, 'L')
        make(b, 'K')
        left, right = read(a, 'E'), read(b, 'E')
        assert left[0] != right[0]
        assert left[1] == right[1] == {'E': 'refused'}
        for dup in ('F', 'L'):
            d = root / ('duplicate-'+dup)
            make(d, 'L', dup)
            compare('duplicate '+dup, read(d, 'E')[1], left[1])
        for omit in ('F', 'L'):
            compare('no digest '+omit, read(a, 'L', 'E', omit=omit)[1],
                    {'E': 'unknown', 'L': 'unknown'})
        for u, v in [(a,b), (b,a)]:
            origin, result = switch(root, u, v)
            print('starting at', u.name, 'incidence', origin)
            compare('switch from '+u.name, result, left[1])
    print('disagreements', failures)
    if '--check' in sys.argv and failures:
        raise SystemExit(1)


if __name__ == '__main__':
    main()
