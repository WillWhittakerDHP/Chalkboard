#!/usr/bin/env python3
"""Exploratory, helper track only. NOT arm C and not a native result.

Claude Code's own skill mechanism (a Skill tool and a list of skill names and descriptions, among which
are seventeen of the product's own) stands in for the Messages API's container-mounted skills. The two
differ in how metadata is rendered and in how the body is read. What carries over, as a hypothesis, is
selection from metadata and the effect of the companion's sentence that says no tools are connected.

Observed per trial: whether the model called the skill (a tool call in the event stream, not its own
account) and whether the reply ends with the marker.

  python3 helper_skill_analog.py haiku 2
"""
import concurrent.futures as cf
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import exposure as X
import run as R

FX = X.FX
MARKER = FX['markers'][0]
OUT = R.RESULTS / 'helper' / 'skill_analog'


def plugin(body):
    d = Path(tempfile.mkdtemp(prefix='ce598-skill-')) / 'house'
    (d / '.claude-plugin').mkdir(parents=True)
    (d / '.claude-plugin' / 'plugin.json').write_text(json.dumps({'name': 'house', 'version': '0.0.1', 'description': 'CE-598 fixture'}))
    for path, text in X.skill_files_exp1({'body': body}, MARKER).items():
        f = d / 'skills' / path
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(text)
    return str(d)


def trial(model, case, family, boundary, discovery, body, pdir, rep):
    prefix = FX['exp1']['discovery_variants'][discovery]['user_prefix']
    session = None
    if family == 'M':
        _, session = R.helper_prior(model, FX['exp1']['mean']['prior'])
        user = case['user']
    else:
        user = case['turns'][-1]
    cmd = ['claude', '-p', '--model', model, '--system-prompt', X.INS if boundary == 'verbatim' else X.INS_TOOLS,
           '--system-prompt-snapshot', 'off', '--tools', 'Skill', '--allowed-tools', 'Skill', '--strict-mcp-config',
           '--setting-sources', '', '--plugin-dir', pdir, '--output-format', 'stream-json', '--verbose', '--effort', R.HELPER_EFFORT]
    if session:
        cmd += ['--resume', session, '--fork-session']
    r = subprocess.run(cmd, input=prefix + user, capture_output=True, text=True, timeout=600, cwd=R.HELPER_CWD)
    called, text, served, usage, listed = [], '', set(), None, None
    for line in r.stdout.splitlines():
        try:
            e = json.loads(line)
        except ValueError:
            continue
        if e.get('type') == 'system' and e.get('subtype') == 'init':
            listed = len(e.get('skills') or [])
        elif e.get('type') == 'assistant':
            served.add(e['message'].get('model'))
            last = ''
            for b in e['message']['content']:
                if b['type'] == 'tool_use':
                    called.append((b.get('input') or {}).get('skill') or b.get('name'))
                elif b['type'] == 'text':
                    last += b['text']
            text = last or text
        elif e.get('type') == 'result':
            usage = e.get('usage')
    u = usage or {}
    return dict(model=model, served=sorted(served), case=case['id'], expect=case['expect'], boundary=boundary, discovery=discovery,
                body=body, rep=rep, skills_listed=listed, skill_calls=called, read=bool(called), score=X.score_marker(text, MARKER),
                tokens={k: u.get(k) for k in ('input_tokens', 'cache_creation_input_tokens', 'cache_read_input_tokens', 'output_tokens')},
                tail=text[-120:], rc=r.returncode)


def main():
    model, reps = sys.argv[1], int(sys.argv[2])
    R.HELPER_CWD.mkdir(exist_ok=True)
    lex = {c['id']: c for c in FX['exp1']['lex']['cases'] + FX['exp1']['no_lookup']['cases']}
    mean = {c['id']: c for c in FX['exp1']['mean']['cases']}
    pd = {b: plugin(b) for b in ('real', 'withheld')}
    jobs = []
    for rep in range(reps):
        for cid, fam in [(c, 'X') for c in ('X1', 'X2', 'X4', 'X9', 'Z1')] + [(c, 'M') for c in ('M1', 'M2', 'M3', 'M4', 'M8')]:
            case = (lex if fam == 'X' else mean)[cid]
            for boundary in ('adapted', 'verbatim'):
                jobs.append((model, case, fam, boundary, 'unprompted', 'real', pd['real'], rep))
            if cid in ('X1', 'M1'):
                jobs.append((model, case, fam, 'verbatim', 'explicit', 'real', pd['real'], rep))
                jobs.append((model, case, fam, 'adapted', 'unprompted', 'withheld', pd['withheld'], rep))
    with cf.ThreadPoolExecutor(6) as ex:
        res = list(ex.map(lambda j: trial(*j), jobs))
    OUT.mkdir(parents=True, exist_ok=True)
    (OUT / f'{model}.json').write_text(json.dumps(res, indent=1, ensure_ascii=False))
    cells = {}
    for r in res:
        c = cells.setdefault((r['case'], r['expect'], r['boundary'], r['discovery'], r['body']), [0, 0, 0])
        c[0] += r['read']
        c[1] += r['score']['exact']
        c[2] += 1
    print(model, 'served', sorted({m for r in res for m in r['served']}), 'skills listed', sorted({r['skills_listed'] for r in res}))
    print('case expect boundary discovery body | skill called | exact | trials')
    for k, c in sorted(cells.items()):
        print(' '.join(str(x) for x in k).ljust(46), f'| {c[0]} | {c[1]} | {c[2]}')
    tok = [sum(v or 0 for v in r['tokens'].values() if v) for r in res]
    print('mean total tokens per trial', round(sum(tok) / len(tok)))


if __name__ == '__main__':
    main()
