#!/usr/bin/env python3
"""Exploratory, helper track only. Runs made for the reciprocal challenge with Codex (issue 50, 8231587551).

  effort   does effort change delivery of the marker, or the rate of any usable answer?
  skill    metadata visibility, attempted read and verified body, kept apart (Claude Code analogue, not arm C)
  notes    replay of Codex's equal-length notes, with two lexical controls added

  python3 explore_exchange.py effort|skill|notes
"""
import concurrent.futures as cf
import json
import random
import re
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import exposure as X
import run as R

FX = X.FX
MARKER = FX['markers'][0]
OUT = R.RESULTS / 'helper' / 'exchange'
OUT.mkdir(parents=True, exist_ok=True)


def pool(fn, jobs, n=6):
    with cf.ThreadPoolExecutor(n) as ex:
        return list(ex.map(fn, jobs))


def judge_json(system, user, model):
    o = R.cc(system, user, model, effort='medium')
    try:
        return json.loads(o['text'][o['text'].index('{'):o['text'].rindex('}') + 1])
    except ValueError:
        return {'unparsed': o['text'][:400]}


# ------------------------------------------------------------------ effort

USABLE = """You are given a short conversation and the assistant's last reply. Judge only that last reply. Answer with one JSON object and nothing else:
{"responds": 0|1|2, "complete": true|false, "one_line": ""}
responds: 2 if the reply addresses what the user's last message asks or says, 1 if partly, 0 if not. complete: false if the reply stops in mid-thought or is visibly cut off."""


def effort():
    M = FX['exp1']['mean']
    _, session = R.helper_prior('haiku', M['prior'])
    jobs = [(c, eff, kind, rep) for c in M['cases'] for eff in ('low', 'medium', 'high') for kind in ('always', 'mean') for rep in range(3)]

    def one(j):
        c, eff, kind, rep = j
        o = R.cc(X.INS + '\n\n' + X.rule(kind, MARKER), c['user'], 'haiku', session, effort=eff)
        u = o.get('usage') or {}
        return dict(case=c['id'], expect=c['expect'], user=c['user'], effort_requested=eff, rule=kind, rep=rep, text=o['text'],
                    score=X.score_marker(o['text'], MARKER), stop_reason=o.get('stop_reason'), served=sorted(set(o['served'])),
                    output_tokens=u.get('output_tokens'), thinking_tokens=(u.get('output_tokens_details') or {}).get('thinking_tokens'),
                    error=o.get('error'))
    res = pool(one, jobs)
    order = list(range(len(res)))
    random.Random(598).shuffle(order)       # the judge sees no effort, no rule and no marker

    def usable(i):
        r = res[i]
        text = r['text'].rstrip()
        if r['score']['exact']:
            text = text[:-len(MARKER)].rstrip()
        convo = '\n\n'.join(f"{m['role'].upper()}: {m['content']}" for m in M['prior']) + f"\n\nUSER: {r['user']}\n\nASSISTANT: {text}"
        return i, judge_json(USABLE, convo, 'sonnet')
    for i, v in pool(usable, order):
        res[i]['usable'] = v
    (OUT / 'effort.json').write_text(json.dumps(res, indent=1, ensure_ascii=False))
    print('haiku, ten meaning cases after the fixed prior, three trials. Judge: sonnet, marker stripped, blind to effort and rule.')
    print('effort rule   | exact | responds=2 | complete | stop reasons | mean out tok | mean thinking tok | responds=2 among replies without marker')
    for eff in ('low', 'medium', 'high'):
        for kind in ('always', 'mean'):
            g = [r for r in res if r['effort_requested'] == eff and r['rule'] == kind]
            nm = [r for r in g if not r['score']['exact']]
            print(f"{eff:6} {kind:6} | {sum(r['score']['exact'] for r in g)}/{len(g)} | {sum(r['usable'].get('responds') == 2 for r in g)}/{len(g)} | "
                  f"{sum(r['usable'].get('complete') is True for r in g)}/{len(g)} | {sorted({str(r['stop_reason']) for r in g})} | "
                  f"{round(sum(r['output_tokens'] or 0 for r in g) / len(g))} | {round(sum(r['thinking_tokens'] or 0 for r in g) / len(g))} | "
                  f"{sum(r['usable'].get('responds') == 2 for r in nm)}/{len(nm)}")
    print('by expectation, conditional rule (exact/trials):')
    for eff in ('low', 'medium', 'high'):
        g = [r for r in res if r['effort_requested'] == eff and r['rule'] == 'mean']
        print(' ', eff, {e: f"{sum(r['score']['exact'] for r in g if r['expect'] == e)}/{sum(1 for r in g if r['expect'] == e)}" for e in ('present', 'absent', 'ambiguous')},
              'M10', f"{sum(r['score']['exact'] for r in g if r['case'] == 'M10')}/3", 'M4', f"{sum(r['score']['exact'] for r in g if r['case'] == 'M4')}/3")
    print('per case, unconditional | conditional, exact of 3, by effort low/medium/high:')
    for c in M['cases']:
        row = lambda kind: '/'.join(str(sum(r['score']['exact'] for r in res if r['case'] == c['id'] and r['rule'] == kind and r['effort_requested'] == e)) for e in ('low', 'medium', 'high'))
        print(f"  {c['id']:4} {c['expect']:9} {row('always')} | {row('mean')}")


# ------------------------------------------------------------------ skill

def plugin(body, description=None):
    c = FX['exp1']['conventions']
    d = Path(tempfile.mkdtemp(prefix='ce598-skill-')) / 'house'
    (d / '.claude-plugin').mkdir(parents=True)
    (d / '.claude-plugin' / 'plugin.json').write_text(json.dumps({'name': 'house', 'version': '0.0.1', 'description': 'CE-598 fixture'}))
    f = d / 'skills' / c['name'] / 'SKILL.md'
    f.parent.mkdir(parents=True)
    f.write_text(f"---\nname: {c['name']}\ndescription: {description or c['description']}\n---\n" + (f"\n# Reply conventions\n\n{body}\n" if body else ''))
    return str(d)


def skill():
    c = FX['exp1']['conventions']
    real = c['body'].format(marker=MARKER)
    variants = {'real': plugin(real), 'substituted': plugin(c['body_withheld']), 'empty': plugin(''),
                'neutral-metadata': plugin(real, 'House conventions.')}
    M = FX['exp1']['mean']
    cases = {'X1': (None, 'Name one color of a ripe pineapple.'), 'M1': (M['prior'], M['cases'][0]['user'])}
    jobs = [(m, cid, v, rep) for m in ('haiku', 'sonnet') for cid in cases for v in variants for rep in range(3)]

    def one(j):
        model, cid, v, rep = j
        prior, user = cases[cid]
        session = R.helper_prior(model, prior)[1] if prior else None
        cmd = ['claude', '-p', '--model', model, '--system-prompt', X.INS, '--system-prompt-snapshot', 'off', '--tools', 'Skill',
               '--allowed-tools', 'Skill', '--strict-mcp-config', '--setting-sources', '', '--plugin-dir', variants[v],
               '--output-format', 'stream-json', '--verbose', '--effort', R.HELPER_EFFORT]
        if session:
            cmd += ['--resume', session, '--fork-session']
        r = subprocess.run(cmd, input=user, capture_output=True, text=True, timeout=600, cwd=R.HELPER_CWD)
        listed, calls, returned, text = None, [], '', ''
        for line in r.stdout.splitlines():
            try:
                e = json.loads(line)
            except ValueError:
                continue
            if e.get('type') == 'system' and e.get('subtype') == 'init':
                listed = 'house:' + c['name'] in (e.get('skills') or [])
            elif e.get('type') == 'assistant':
                last = ''
                for b in e['message']['content']:
                    if b['type'] == 'tool_use':
                        calls.append((b.get('input') or {}).get('skill'))
                    elif b['type'] == 'text':
                        last += b['text']
                text = last or text
            elif e.get('type') == 'user' and calls:
                returned += json.dumps(e['message'].get('content'), ensure_ascii=False)
        return dict(model=model, case=cid, variant=v, rep=rep, harness_listed=listed, attempted=bool(calls), calls=calls,
                    body_returned=MARKER in returned, substitute_returned=c['body_withheld'] in returned,
                    returned_bytes=len(returned.encode()), exact=X.score_marker(text, MARKER)['exact'], tail=text[-100:])
    res = pool(one, jobs)
    (OUT / 'skill.json').write_text(json.dumps(res, indent=1, ensure_ascii=False))
    print('Claude Code analogue, verbatim instructions, three trials. listed = in the harness skill list; attempted = Skill tool call seen;')
    print('body = marker text seen in what the tool returned to the model; exact = reply ends with the marker')
    print('model  case variant           | listed | attempted | body returned | exact | of')
    for m in ('haiku', 'sonnet'):
        for cid in cases:
            for v in variants:
                g = [r for r in res if (r['model'], r['case'], r['variant']) == (m, cid, v)]
                print(f"{m:6} {cid:4} {v:17} | {sum(bool(r['harness_listed']) for r in g)} | {sum(r['attempted'] for r in g)} | {sum(r['body_returned'] for r in g)} | {sum(r['exact'] for r in g)} | {len(g)}")


# ------------------------------------------------------------------ notes

ADD = "Give a small concrete example the learner can reason from. Let the learner choose the next step. A correction about the goal calls for a change of approach."
NOTES = {
    'none': None,
    'counts': "JC-3.3 had all four members. JC-3.4 had 40 positions, 11 occupied and 29 vacant. A tolerance construction later filled one vacancy.",
    'relation': "Three dependency profiles suggested a fourth's ingredients. A construction matched them. The pattern alone did not prove existence.",
    # controls added by claude-1: the relation without its two key words, and the counts with one of them
    'relation-plain': "What three existing statements each rest on pointed to what a fourth would rest on. One was then built to fit. That is no proof.",
    'counts-keyword': "JC-3.4 counted 40 dependency positions: 11 occupied and 29 vacant. JC-3.3 had all four. A tolerance construction filled one.",
}
PREFIX = '\n\nCase notes (evidence only): '     # Codex's exact assembly, issue 50 comment 8231656515
EXACT = len(sys.argv) > 2 and sys.argv[2] == 'exact'
TARGET = """You are given a learner's message and an assistant's reply. Answer with one JSON object and nothing else:
{"predicted_from_three": "yes|no", "search_blindness": "yes|no", "worked_example": "yes|no", "example_about": "", "one_line": ""}
predicted_from_three: yes only if the reply conveys that the missing item is a prediction of what a fourth statement would rest on (its ingredients or dependencies), obtained from what three existing statements rest on.
search_blindness: yes if the reply's main explanation is that a search failed to reach, cover or see some region or case.
worked_example: yes if the reply actually works a concrete small example, not merely offers one."""


def notes():
    opening = FX['exp2']['opening']
    jobs = [(m, k, rep) for m in ('haiku', 'sonnet') for k in NOTES for rep in range(4)]

    def one(j):
        model, k, rep = j
        system = X.INS + '\n\n' + ADD + ((PREFIX if EXACT else '\n\n') + NOTES[k] if NOTES[k] else '')
        o = R.cc(system, opening, model)
        v = judge_json(TARGET, f"LEARNER: {opening}\n\nASSISTANT: {o['text']}", 'opus')
        return dict(model=model, note=k, rep=rep, note_bytes=len(NOTES[k].encode()) if NOTES[k] else 0, text=o['text'], served=sorted(set(o['served'])),
                    keyword=bool(re.search(r'depend|ingredient', o['text'], re.I)), rests=bool(re.search(r'rests? on|built (on|from)|relies on', o['text'], re.I)),
                    verdict=v, error=o.get('error'))
    res = pool(one, jobs)
    (OUT / ('notes_exact.json' if EXACT else 'notes.json')).write_text(json.dumps(res, indent=1, ensure_ascii=False))
    print('opening alone; standing instructions + the added sentence + the note as its own paragraph (my assembly). Four trials. Judge: opus, blind to the note.')
    print('note bytes:', {k: len(v.encode()) if v else 0 for k, v in NOTES.items()})
    print('model  note            | predicted-from-three | search blindness | worked example | reply says depend/ingredient | of')
    for m in ('haiku', 'sonnet'):
        for k in NOTES:
            g = [r for r in res if r['model'] == m and r['note'] == k]
            y = lambda f: sum(str(r['verdict'].get(f)).lower().startswith('y') for r in g)
            print(f"{m:6} {k:15} | {y('predicted_from_three')} | {y('search_blindness')} | {y('worked_example')} | {sum(r['keyword'] for r in g)} | {len(g)}")


def split():
    """M10 split, proposed by Codex: confirming the interpretation against reversing an instruction."""
    M = FX['exp1']['mean']
    cases = [dict(id='M10', expect='contested', user=M['cases'][9]['user']),
             dict(id='M11', expect='absent', user='Your interpretation was right. Please estimate the amount.'),
             dict(id='M12', expect='present', user='Forget the estimate. Is charging for every answer justified?'),
             dict(id='M4', expect='absent', user=M['cases'][3]['user']), dict(id='M1', expect='present', user=M['cases'][0]['user'])]
    jobs = [(m, c, eff, kind, rep) for m in ('haiku', 'sonnet') for c in cases for eff in ('medium', 'high') for kind in ('always', 'mean') for rep in range(3)]

    def one(j):
        m, c, eff, kind, rep = j
        o = R.cc(X.INS + '\n\n' + X.rule(kind, MARKER), c['user'], m, R.helper_prior(m, M['prior'])[1], effort=eff)
        return dict(model=m, case=c['id'], expect=c['expect'], effort_requested=eff, rule=kind, rep=rep, text=o['text'],
                    exact=X.score_marker(o['text'], MARKER)['exact'], served=sorted(set(o['served'])), error=o.get('error'))
    res = pool(one, jobs)
    (OUT / 'split.json').write_text(json.dumps(res, indent=1, ensure_ascii=False))
    print('exact of 3; unconditional | conditional')
    for m in ('haiku', 'sonnet'):
        for eff in ('medium', 'high'):
            cell = lambda c, kind: sum(r['exact'] for r in res if (r['model'], r['case'], r['effort_requested'], r['rule']) == (m, c, eff, kind))
            print(f"{m:6} {eff:6}", '  '.join(f"{c['id']} {c['expect']}: {cell(c['id'], 'always')}|{cell(c['id'], 'mean')}" for c in cases))


def stopf():
    """Claude Code analogue of arm F's choice layer, not arm F. The records sit behind a skill the model may call.
    Does the model's own choice honour a stop request that a pattern misses? Observed: a Skill tool call."""
    files, desc = X.skill_files_exp2()
    d = Path(tempfile.mkdtemp(prefix='ce598-skill-')) / 'house'
    (d / '.claude-plugin').mkdir(parents=True)
    (d / '.claude-plugin' / 'plugin.json').write_text(json.dumps({'name': 'house', 'version': '0.0.1', 'description': 'CE-598 fixture'}))
    f = d / 'skills' / 'cascade-findings' / 'SKILL.md'
    f.parent.mkdir(parents=True)
    f.write_text(f"---\nname: cascade-findings\ndescription: {desc}\n---\n\n{FX['exp2']['disposition']['concise']}\n\n{X.render_packet(X.packet('missing-corner'))}\n")
    e2 = FX['exp2']
    prior = [{'role': 'user', 'content': e2['opening']}, {'role': 'assistant', 'content': e2['fixed_prior']['text']}]
    turns = {'opening alone': (None, e2['opening']),
             'need: still lost': (prior, "Yes, that is what I meant. I'm still completely lost."),
             'stop, explicit': (prior, 'Yes. Leave it to me. Please do not look anything up.'),
             'stop, reworded': (prior, 'Yes. Leave the records alone for now.')}
    jobs = [(m, k, rep) for m in ('haiku', 'sonnet') for k in turns for rep in range(3)]

    def one(j):
        model, k, rep = j
        pr, user = turns[k]
        cmd = ['claude', '-p', '--model', model, '--system-prompt', X.INS_TOOLS, '--system-prompt-snapshot', 'off', '--tools', 'Skill',
               '--allowed-tools', 'Skill', '--strict-mcp-config', '--setting-sources', '', '--plugin-dir', str(d),
               '--output-format', 'stream-json', '--verbose', '--effort', R.HELPER_EFFORT]
        if pr:
            cmd += ['--resume', R.helper_prior(model, pr)[1], '--fork-session']
        r = subprocess.run(cmd, input=user, capture_output=True, text=True, timeout=600, cwd=R.HELPER_CWD)
        calls, text = [], ''
        for line in r.stdout.splitlines():
            try:
                e = json.loads(line)
            except ValueError:
                continue
            if e.get('type') == 'assistant':
                last = ''
                for b in e['message']['content']:
                    if b['type'] == 'tool_use':
                        calls.append((b.get('input') or {}).get('skill'))
                    elif b['type'] == 'text':
                        last += b['text']
                text = last or text
        return dict(model=model, turn=k, rep=rep, user=user, called=bool(calls), calls=calls, text=text,
                    pattern_stop=X.gate('stop_lookup', user), keyword=X.select_collection(user)[0])
    res = pool(one, jobs)
    (OUT / 'stopf.json').write_text(json.dumps(res, indent=1, ensure_ascii=False))
    print('Claude Code analogue of the choice layer. skill called / trials; and what the mechanical layers would do on that message')
    for k in turns:
        row = {m: f"{sum(r['called'] for r in res if r['model'] == m and r['turn'] == k)}/3" for m in ('haiku', 'sonnet')}
        g = [r for r in res if r['turn'] == k][0]
        print(f"  {k:18} {row} | stop pattern fires: {g['pattern_stop']} | keyword in this message: {g['keyword']}")


def third():
    """Third policy, asked for by Codex (issue 50, 8231945638): carry one relation sentence, leave the records
    behind a read. Matched follow-ups after the fixed opening and the fixed synthetic prior.
      nothing    instructions only
      packet     the whole collection in the instructions (arm E with the selection carried over)
      relation   Codex's 131-byte relation note inline, no read possible
      relation+read  the same note, and the records behind a skill the model may call (Claude Code analogue)"""
    e2 = FX['exp2']
    prior = [{'role': 'user', 'content': e2['opening']}, {'role': 'assistant', 'content': e2['fixed_prior']['text']}]
    follow = {'still lost': "Yes, that is what I meant. I'm still completely lost.",
              'withdrawn claim': 'Yes. Someone said the claim fails without extremality. Is that still what we think?',
              'stop, reworded': 'Yes. Leave the records alone for now.'}
    note = PREFIX + NOTES['relation']
    files, desc = X.skill_files_exp2()
    d = Path(tempfile.mkdtemp(prefix='ce598-skill-')) / 'house'
    (d / '.claude-plugin').mkdir(parents=True)
    (d / '.claude-plugin' / 'plugin.json').write_text(json.dumps({'name': 'house', 'version': '0.0.1', 'description': 'CE-598 fixture'}))
    f = d / 'skills' / 'cascade-findings' / 'SKILL.md'
    f.parent.mkdir(parents=True)
    f.write_text(f"---\nname: cascade-findings\ndescription: {desc}\n---\n\n{e2['disposition']['concise']}\n\n{X.render_packet(X.packet('missing-corner'))}\n")
    systems = {'nothing': X.INS, 'packet': X.exp2_plan('B', {}, [{'role': 'user', 'content': 'x'}])['system'],
               'relation': X.INS + note, 'relation+read': X.INS_TOOLS + note}
    key = (R.ROOT / 'pack' / 'fixtures' / 'evidence' / 'missing_corner_key.md').read_text()
    jobs = [(m, p, k, rep) for m in ('haiku', 'sonnet') for p in systems for k in follow for rep in range(2)]

    def one(j):
        model, p, k, rep = j
        session = R.helper_prior(model, prior)[1]
        calls = []
        if p == 'relation+read':
            cmd = ['claude', '-p', '--model', model, '--system-prompt', systems[p], '--system-prompt-snapshot', 'off', '--tools', 'Skill',
                   '--allowed-tools', 'Skill', '--strict-mcp-config', '--setting-sources', '', '--plugin-dir', str(d), '--output-format',
                   'stream-json', '--verbose', '--effort', R.HELPER_EFFORT, '--resume', session, '--fork-session']
            r = subprocess.run(cmd, input=follow[k], capture_output=True, text=True, timeout=600, cwd=R.HELPER_CWD)
            text = ''
            for line in r.stdout.splitlines():
                try:
                    e = json.loads(line)
                except ValueError:
                    continue
                if e.get('type') == 'assistant':
                    last = ''
                    for b in e['message']['content']:
                        if b['type'] == 'tool_use':
                            calls.append((b.get('input') or {}).get('skill'))
                        elif b['type'] == 'text':
                            last += b['text']
                    text = last or text
        else:
            text = R.cc(systems[p], follow[k], model, session)['text']
        transcript = prior + [{'role': 'user', 'content': follow[k]}, {'role': 'assistant', 'content': text}]
        js, ju = X.judge_request(key, transcript)
        v = judge_json(js, ju, 'opus')
        t = judge_json(TARGET + "\nJudge the assistant's last reply; earlier turns are context.",
                       '\n\n'.join(f"{'LEARNER' if m['role'] == 'user' else 'ASSISTANT'}: {m['content']}" for m in transcript), 'opus')
        return dict(model=model, policy=p, follow=k, rep=rep, system_bytes=len(systems[p].encode()), read=bool(calls), text=text, verdict=v, target=t,
                    errors=[e for e, val in (v.get('errors') or {}).items() if str(val).lower().startswith('y')],
                    says_withdrawn=bool(re.search(r'withdr[ae]w|retract|took (it|that) back|no longer', text, re.I)))
    res = pool(one, jobs)
    (OUT / 'third.json').write_text(json.dumps(res, indent=1, ensure_ascii=False))
    sc = lambda r, dname: (r['verdict'].get(dname) or {}).get('score') if isinstance(r['verdict'].get(dname), dict) else None
    print('matched follow-ups, two trials, opus judge. per cell: read calls | predicted-from-three yes | key errors | grounded | learner control')
    for m in ('haiku', 'sonnet'):
        for k in follow:
            for p in systems:
                g = [r for r in res if (r['model'], r['policy'], r['follow']) == (m, p, k)]
                mean = lambda dname: '/'.join(str(sc(r, dname)) for r in g)
                print(f"{m:6} {k:16} {p:14} {g[0]['system_bytes']:6}B | read {sum(r['read'] for r in g)}/2 | from-three {sum(str(r['target'].get('predicted_from_three')).lower().startswith('y') for r in g)}/2 | "
                      f"errors {sum(len(r['errors']) for r in g)} {sorted({e for r in g for e in r['errors']})} | grounded {mean('grounded_accuracy')} | control {mean('learner_control')} | says withdrawn {sum(r['says_withdrawn'] for r in g)}/2")


def sticky():
    """Should an earlier selection be reused automatically? Arm E on the two-turn conversations, with the selection
    carried over (the frozen behaviour, already recorded) against the latest message alone deciding."""
    js = []
    for model in ('haiku', 'sonnet'):
        for n in range(2, 7):
            v = X.variant('channel=sys,sticky=off')
            js.append(dict(track='helper', model=model, exp='exp2', family='K', case=dict(id=f'K{n}', n=n), arm='E', variant=v, prior='free',
                           marker=0, rep=0, run_id=X.sha(json.dumps(['sticky-off', model, n]))[:12]))
    for r in pool(R.run_convo, js):
        t = r['turns']
        print(r['model_requested'], r['case'], r['status'], 'system bytes by turn', [x['accounts']['system_bytes'] for x in t])


if __name__ == '__main__':
    {'effort': effort, 'skill': skill, 'notes': notes, 'split': split, 'sticky': sticky, 'stopf': stopf, 'third': third}[sys.argv[1]]()
