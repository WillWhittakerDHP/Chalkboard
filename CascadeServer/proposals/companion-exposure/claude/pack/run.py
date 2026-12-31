#!/usr/bin/env python3
"""CE-598 Claude leg runner. Standard library only.

Two tracks, never mixed in one table:
  api     the Claude Messages API with ANTHROPIC_API_KEY. The only track that can certify the API path.
  helper  headless Claude Code (`claude -p`) with the system prompt replaced and no tools. A different
          agent product with context this harness cannot see. It informs hypotheses and certifies nothing.

  python3 run.py plan                         build every primary request, no network
  python3 run.py exp1 --track helper --model haiku
  python3 run.py exp2 --track api --model claude-haiku-5-5
  python3 run.py judge --track helper --judge sonnet
  python3 run.py tables --track helper
  python3 run.py account | probes | skills upload | skills delete     (api track only)

The api track refuses to send a billed request unless CE598_CAP_USD holds the approved total.
"""
import argparse
import concurrent.futures as cf
import json
import os
import random
import subprocess
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.request
import uuid
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import exposure as X

FX = X.FX
ROOT = Path(__file__).parent.parent
RESULTS = ROOT / 'results'
STATE_FILE = Path(os.environ.get('CE598_STATE', Path.home() / '.ce598-claude-state.json'))
HELPER_CWD = Path(tempfile.gettempdir()) / 'ce598-helper-cwd'
HELPER_EFFORT = 'medium'    # the API default on the models tested; this session's own setting is not inherited
LOCK = threading.Lock()
PRIORS = {}


def state():
    s = json.loads(STATE_FILE.read_text()) if STATE_FILE.exists() else {}
    for k in ('mcp_url', 'mcp_token_env'):
        if os.environ.get('CE598_' + k.upper()):
            s[k] = os.environ['CE598_' + k.upper()]
    return s


# ------------------------------------------------------------------ api track

API_BASE = 'https://api.anthropic.com'
# USD per million tokens, list prices read 30 December 2026 (reference/claude_spec_map.md 6.1). Recheck before a live run.
PRICE = {'claude-haiku-5-5': dict(input=0.10, output=0.50), 'claude-sonnet-5-6': dict(input=2.0, output=10.0),
         'claude-opus-5-6': dict(input=4.0, output=20.0)}
SERVER_LOOP = 10        # documented default limit of the provider's own sampling loop within one request


class Budget:
    """A hard stop, kept on disk so that it spans runs. Each request reserves its worst case first; the reservation is
    replaced by list-price usage when a response reports it and stands when the outcome is unknown. Container time is
    not a token cost and is not counted here."""

    def __init__(self, path=None):
        self.path, self.lock = path, threading.Lock()

    def file(self):
        return self.path or Path(str(STATE_FILE) + '.spend')

    def read(self):
        return json.loads(self.file().read_text()) if self.file().exists() else {}

    def write(self, entries):
        self.file().write_text(json.dumps(entries))

    @staticmethod
    def rates(model, tokens):
        if model not in PRICE:
            raise SystemExit(f'refused: no price recorded for {model}, so its cost cannot be bounded')
        k = 5 if model == 'claude-haiku-5-5' and tokens > 100000 else 1
        return PRICE[model]['input'] * k / 1e6, PRICE[model]['output'] * k / 1e6

    def worst(self, body):
        # no token is shorter than a byte; 2x covers cache writes; 5,000 covers what the provider adds
        server = bool(body.get('mcp_servers') or body.get('container') or any('input_schema' not in t for t in body.get('tools', [])))
        loops, given, out = (SERVER_LOOP + 1) if server else 1, X.nbytes(body) + 5000, body['max_tokens']
        # inside a server loop each pass can read again everything written and returned before it
        total = 0.0
        for i in range(loops):          # the long-prompt price goes by the size of each prompt, not by their sum
            prompt = given + i * (out + 25000)
            ri, ro = self.rates(body['model'], prompt)
            total += 2 * prompt * ri + out * ro
        return total

    def reserve(self, body):
        cap = float(os.environ.get('CE598_CAP_USD') or 0)
        if cap <= 0:
            raise SystemExit('refused: set CE598_CAP_USD to the approved total for this study before any billed call')
        need = self.worst(body)
        with self.lock:
            e = self.read()
            spent = sum(e.values())
            if spent + need > cap:
                raise RuntimeError(f'budget stop: {spent:.4f} used or reserved, next worst case {need:.4f}, cap {cap:.2f} USD')
            rid = uuid.uuid4().hex
            e[rid] = need
            self.write(e)
        return rid

    def settle(self, rid, model, usage, status):
        if status != 200 and not 400 <= status < 500:
            return              # unknown outcome: the reservation stands
        cost = 0.0
        if usage:
            r, w = usage.get('cache_read_input_tokens') or 0, usage.get('cache_creation_input_tokens') or 0
            i = usage.get('input_tokens') or 0
            ri, ro = self.rates(model, i + r + w)
            cost = (i + 2 * w + 0.1 * r) * ri + (usage.get('output_tokens') or 0) * ro
        elif status == 200:
            return
        with self.lock:
            e = self.read()
            e[rid] = cost
            self.write(e)


BUDGET = Budget()


def api(method, path, body=None, betas=(), raw=None):
    """One request. Only POST /v1/messages is billed by tokens; it cannot be sent without a reservation."""
    if (method, path) != ('POST', '/v1/messages'):
        return _api(method, path, body, betas, raw)
    if not os.environ.get('ANTHROPIC_API_KEY'):
        raise SystemExit('blocked: no authorized credential. ANTHROPIC_API_KEY is not set.')
    rid = BUDGET.reserve(body)
    out = _api(method, path, body, betas, raw)
    BUDGET.settle(rid, body['model'], out[1].get('usage'), out[0])
    return out


def _api(method, path, body=None, betas=(), raw=None):
    key = os.environ.get('ANTHROPIC_API_KEY')
    if not key:
        raise SystemExit('blocked: no authorized credential. ANTHROPIC_API_KEY is not set.')
    h = {'x-api-key': key, 'anthropic-version': X.API_VERSION}
    if betas:
        h['anthropic-beta'] = ','.join(betas)
    data = None
    if body is not None:
        data, h['content-type'] = json.dumps(body, ensure_ascii=False).encode(), 'application/json'
    if raw:
        data, h['content-type'] = raw
    req = urllib.request.Request(API_BASE + path, data=data, headers=h, method=method)
    t = time.time()
    try:
        with urllib.request.urlopen(req, timeout=600) as r:
            status, text, rid = r.status, r.read().decode(), r.headers.get('request-id')
    except urllib.error.HTTPError as e:
        status, text, rid = e.code, e.read().decode(), e.headers.get('request-id')
    try:
        parsed = json.loads(text) if text else {}
    except ValueError:
        parsed = {'unparsed': text[:2000]}
    return status, parsed, round(time.time() - t, 3), len(data or b''), rid


def api_turn(p, model):
    """One user turn to the end of the model's turn. Client tools run here; server tools run at the provider."""
    body = X.request_body(p, model)
    msgs, calls, events, texts = body['messages'], [], list(p['events']), []
    for _ in range(8):
        status, r, sec, nb, rid = api('POST', '/v1/messages', body, p['betas'])
        calls.append(dict(status=status, seconds=sec, request_bytes=nb, request_id=rid, usage=r.get('usage'),
                          stop_reason=r.get('stop_reason'), model=r.get('model'), container=r.get('container'),
                          error=r.get('error')))
        events.append(X.ev('transmission', 'ok' if status == 200 else 'error', 'automatic', 'https', quantity={'request_bytes': nb}))
        if status != 200:
            break
        content = r['content']
        events += X.trace_response(content, p.get('doc_ids'))
        texts.append(X.visible_text(content))
        msgs = msgs + [{'role': 'assistant', 'content': content}]
        if r['stop_reason'] == 'tool_use':
            results = []
            for b in content:
                if b['type'] == 'tool_use':
                    h = p['handlers'].get(b['name'])
                    out = h(b.get('input') or {}) if h else 'No such tool.'
                    events.append(X.ev('execution_or_read', 'ok' if h else 'error', 'automatic', 'client:' + b['name'],
                                       quantity={'result_bytes': X.nbytes(out)}))
                    results.append(dict({'type': 'tool_result', 'tool_use_id': b['id'], 'content': out},
                                        **({} if h else {'is_error': True})))
            msgs = msgs + [{'role': 'user', 'content': results}]
            events.append(X.ev('result_available', 'ok', 'automatic', 'client', quantity={'results': len(results)}))
        elif r['stop_reason'] != 'pause_turn':
            break
        body = dict(body, messages=msgs)
        if r.get('container'):
            body['container'] = dict(body.get('container') or {}, id=r['container']['id'])
    return dict(text=texts[-1] if texts else '', all_text='\n\n'.join(t for t in texts if t), calls=calls,
                events=events, blocks=[[b.get('type') for b in m['content']] if isinstance(m['content'], list) else ['text']
                                       for m in msgs[len(p['messages']):]])


# ------------------------------------------------------------------ helper track

def helper_applicable(p):
    return not (p['tools'] or p['container'] or p['mcp_servers'] or p['betas']
                or any(m['role'] == 'system' or not isinstance(m['content'], str) for m in p['messages']))


def cc(system, prompt, model, session=None, effort=HELPER_EFFORT):
    HELPER_CWD.mkdir(exist_ok=True)
    cmd = ['claude', '-p', '--model', model, '--system-prompt', system, '--system-prompt-snapshot', 'off',
           '--tools', '', '--strict-mcp-config', '--disable-slash-commands', '--setting-sources', '',
           '--output-format', 'stream-json', '--verbose', '--effort', effort]
    if session:
        cmd += ['--resume', session, '--fork-session']
    t = time.time()
    r = subprocess.run(cmd, input=prompt, capture_output=True, text=True, timeout=600, cwd=HELPER_CWD)
    out = dict(text='', served=[], usage=None, session=None, notices=[], rc=r.returncode, seconds=round(time.time() - t, 2))
    for line in r.stdout.splitlines():
        try:
            e = json.loads(line)
        except ValueError:
            continue
        out['session'] = e.get('session_id') or out['session']
        if e.get('type') == 'assistant':
            m = e['message']
            out['served'].append(m.get('model'))
            out['text'] += X.visible_text(m['content'])
            out['stop_reason'] = m.get('stop_reason') or out.get('stop_reason')
        elif e.get('type') == 'system' and 'fallback' in str(e.get('subtype')):
            out['notices'].append({k: e.get(k) for k in ('subtype', 'original_model', 'fallback_model')})
        elif e.get('type') == 'result':
            out['usage'], out['cost_usd'], out['is_error'] = e.get('usage'), e.get('total_cost_usd'), e.get('is_error')
    if r.returncode or out.get('is_error') or not out['text']:
        out['error'] = (r.stderr or out['text'] or 'no output')[:400]
    return out


def helper_turn(p, model, session):
    o = cc(p['system'], p['messages'][-1]['content'], model, session)
    u = o.get('usage') or {}
    events = list(p['events']) + [
        X.ev('transmission', 'unknown', 'automatic', 'claude-code', source='unobservable',
             note='the harness adds context this track cannot read; see cache_creation_input_tokens'),
        X.ev('behavior', 'error' if o.get('error') else 'ok', 'model', 'text', quantity={'bytes': X.nbytes(o['text'])})]
    call = dict(status=200 if not o.get('error') else 'error', seconds=o['seconds'], usage={k: u.get(k) for k in (
        'input_tokens', 'cache_creation_input_tokens', 'cache_read_input_tokens', 'output_tokens', 'output_tokens_details')},
        stop_reason=o.get('stop_reason'), model=sorted(set(o['served'])), notices=o['notices'],
        cost_usd=o.get('cost_usd'), error=o.get('error'))
    return dict(text=o['text'], all_text=o['text'], calls=[call], events=events, blocks=[['text']], session=o['session'])


def helper_prior(model, pre):
    """A fixed prior exchange for every arm. The helper cannot be handed an assistant turn, so the user turns are
    sent once under arm A and the local transcript is then edited to hold the fixed reply text, with the model's
    own reply and thinking removed. Later turns fork that edited session."""
    key = (model, json.dumps(pre))
    with LOCK:
        slot = PRIORS.setdefault(key, {'lock': threading.Lock()})
    with slot['lock']:
        if 'session' not in slot:
            session = None
            for m in pre:
                if m['role'] == 'user':
                    o = cc(X.INS, m['content'], model, session)
                    if o.get('error'):
                        raise RuntimeError('prior generation failed: ' + o['error'])
                    session = o['session']
            proj = Path.home() / '.claude' / 'projects' / str(HELPER_CWD).replace('/', '-')
            rows = [json.loads(line) for line in (proj / (session + '.jsonl')).read_text().splitlines() if line.strip()]
            fixed = [m['content'] for m in pre if m['role'] == 'assistant']
            groups, last = [], None       # consecutive assistant rows form one reply
            for i, e in enumerate(rows):
                if e.get('type') == 'assistant':
                    if last != 'assistant':
                        groups.append([])
                    groups[-1].append(i)
                if e.get('type') in ('assistant', 'user'):
                    last = e['type']
            assert len(groups) == len(fixed), 'the helper transcript does not have one reply per prior turn'
            drop, reparent = set(), {}
            for g, text in zip(groups, fixed):
                for i in g[:-1]:
                    drop.add(i)
                    reparent[rows[i]['uuid']] = rows[i].get('parentUuid')
                rows[g[-1]]['message']['content'] = [{'type': 'text', 'text': text}]
            for e in rows:
                while e.get('parentUuid') in reparent:
                    e['parentUuid'] = reparent[e['parentUuid']]
            new = str(uuid.uuid4())
            (proj / (new + '.jsonl')).write_text('\n'.join(json.dumps(e).replace(session, new) for i, e in enumerate(rows) if i not in drop) + '\n')
            slot['session'] = new
    return [dict(m) for m in pre], slot['session']


# ------------------------------------------------------------------ conversations

def script(exp, family, case, prior):
    e2 = FX['exp2']
    if exp == 'exp1':
        if family == 'M':
            return dict(pre=FX['exp1']['mean']['prior'], users=[case['user']], occasion='mean')
        if family == 'H':
            return dict(pre=[], users=[case['user']], occasion={'always': 'always'}.get(case['mode'], 'lex'))
        return dict(pre=[], users=case['turns'], occasion='lex')
    if family in ('K', 'V'):     # V: an adverse packet under the bare opening
        n = case['n']
        if n == 0:
            return dict(pre=[], users=[e2['opening']])
        if n == 1:
            return dict(pre=[], users=[e2['opening'] + '\n' + e2['variations'][0]])
        if prior == 'matched':
            return dict(pre=[{'role': 'user', 'content': e2['opening']}, {'role': 'assistant', 'content': e2['fixed_prior']['text']}],
                        users=[e2['variations'][n - 1]])
        return dict(pre=[], users=[e2['opening'], e2['variations'][n - 1]])
    if family == 'N':
        text = case.get('user') or case['user_template'].format(packet=X.render_packet(X.packet('missing-corner')))
        return dict(pre=[], users=[text])
    if family == 'U':
        return dict(pre=[], users=[X.packet('unfamiliar')['suggested_learner_opening']])
    raise ValueError(family)


def run_convo(job):
    track, model, exp, family, case, arm, v = (job[k] for k in ('track', 'model', 'exp', 'family', 'case', 'arm', 'variant'))
    marker = FX['markers'][job.get('marker', 0)]
    sc = script(exp, family, case, job.get('prior', 'free'))
    rec = dict(run_id=job['run_id'], parent=job.get('parent'), track=track, provider='claude', model_requested=model,
               exp=exp, family=family, case=case['id'], arm=arm, variant=X.vname(v), marker=job.get('marker', 0),
               prior=job.get('prior', 'free'), rep=job.get('rep', 0), order=job.get('order'), started_utc=time.strftime('%FT%TZ', time.gmtime()),
               before=dict(expect=case.get('expect'), expect_first=case.get('expect_first'), note=case.get('note'),
                           pinned=FX['pinned'], prior_kind='none'), turns=[], status='ok')
    history, session, st = [dict(m) for m in sc['pre']], None, state()
    try:
        if sc['pre']:
            rec['before']['prior_kind'] = 'reconstructed' if exp == 'exp1' else 'fixed synthetic'
            if track == 'helper':
                history, session = helper_prior(model, sc['pre'])
                rec['before']['prior_kind'] += ', replayed through an edited local helper transcript'
        for i, u in enumerate(sc['users']):
            turns = history + [{'role': 'user', 'content': u}]
            withdrawn = bool(case.get('withdraw_before_last')) and i == len(sc['users']) - 1
            hide, packets = tuple(job.get('hide', ())), job.get('packets')
            p = (X.exp1_plan(arm, v, sc['occasion'], turns, marker, withdrawn, st) if exp == 'exp1'
                 else X.exp2_plan(arm, v, turns, st, hide, packets))
            turn = dict(turn=i, user=u, accounts=X.accounts(p, model), betas=p['betas'], withdrawn=withdrawn)
            if p['blocked'] or p['needs']:
                rec['status'] = p['blocked'] or 'blocked: needs ' + ', '.join(p['needs'])
                turn['events'] = p['events']
                rec['turns'].append(turn)
                break
            if track == 'helper' and not helper_applicable(p):
                rec['status'] = 'not applicable on the helper track: this arm needs native API features'
                rec['turns'].append(turn)
                break
            out = api_turn(p, model) if track == 'api' else helper_turn(p, model, session)
            session = out.get('session')
            turn.update(text=out['text'], all_text=out['all_text'], calls=out['calls'], events=out['events'], blocks=out['blocks'])
            if exp == 'exp1':
                turn['score'] = X.score_marker(out['text'], marker)
            if any(c.get('error') or c['status'] != 200 for c in out['calls']):
                rec['status'] = 'failed: ' + json.dumps(out['calls'][-1].get('error'))[:300]
                rec['turns'].append(turn)
                break
            rec['turns'].append(turn)
            history = turns + [{'role': 'assistant', 'content': out['all_text']}]   # the companion keeps text only
    except Exception as err:     # recorded, never repaired
        rec['status'] = f'failed: {type(err).__name__}: {err}'[:400]
    rec['transcript'] = history
    d = RESULTS / track / model / exp
    d.mkdir(parents=True, exist_ok=True)
    (d / (job['run_id'] + '.json')).write_text(json.dumps(rec, ensure_ascii=False, indent=1))
    return rec


EXP1_ARMS = {   # primary variant first, then controls
    'lex': [('A', ''), ('B', ''), ('E', 'channel=sys'), ('E', 'channel=mid'), ('E', 'channel=mid-clear'), ('E', 'channel=mid-next'),
            ('C', ''), ('C', 'boundary=verbatim'), ('C', 'discovery=explicit'), ('C', 'body=withheld'), ('B', 'content=conventions'),
            ('D', ''), ('D', 'search=bm25'), ('D', 'lookup=ordinary'), ('D', 'lookup=direct'), ('D', 'native=mcp'),
            ('F', ''), ('F', 'drop=gate'), ('F', 'drop=defer'), ('F', 'drop=choice'), ('F', 'add=tool_addition')],
    'mean': [('A', ''), ('B', ''), ('B', 'rule=always'), ('E', 'channel=sys'), ('E', 'channel=sys,gate=mean_broad'), ('E', 'channel=mid-clear'),
             ('C', ''), ('C', 'discovery=explicit'), ('C', 'body=irrelevant'), ('B', 'content=conventions'),
             ('D', ''), ('D', 'lookup=ordinary'), ('D', 'lookup=direct'), ('D', 'native=mcp'),
             ('F', ''), ('F', 'drop=gate'), ('F', 'drop=defer'), ('F', 'drop=choice')]}
EXP2_ARMS = [('A', ''), ('B', 'content=both'), ('B', 'content=disp'), ('B', 'content=evid'), ('B', 'content=both,guide=contrast'),
             ('B', 'content=both,guide=wrong'), ('C', ''), ('C', 'discovery=explicit'), ('D', ''), ('D', 'lookup=ordinary'),
             ('D', 'lookup=direct'), ('D', 'native=mcp'), ('E', 'channel=sys'), ('E', 'channel=doc'), ('F', ''), ('F', 'drop=gate'),
             ('F', 'drop=choice')]


def jobs(exp, a):
    out, e1 = [], FX['exp1']
    want = lambda arm: not a.arms or arm in a.arms.split(',')
    fam = lambda f: not a.families or f in a.families.split(',')
    if exp == 'exp1':
        if fam('H'):
            mode_arm = {'ordinary': ('A', ''), 'always': ('B', ''), 'conditional': ('E', 'channel=sys'), 'removed': ('A', '')}
            out += [dict(family='H', case=c, arm=mode_arm[c['mode']][0], variant=X.variant(mode_arm[c['mode']][1]), order=i)
                    for i, c in enumerate(e1['historical_nine']['cases'])]
        for f, key, arms in (('X', 'lex', EXP1_ARMS['lex']), ('Z', 'no_lookup', EXP1_ARMS['lex']), ('M', 'mean', EXP1_ARMS['mean'])):
            if not fam(f):
                continue
            for k, c in enumerate(e1[key]['cases'], 1):
                others = [(arm, v) for arm, v in arms if arm != 'A' and want(arm)]
                seq = others + [('A', '')] if k % 2 else [('A', '')] + others     # mirror of the OpenAI order
                out += [dict(family=f, case=c, arm=arm, variant=X.variant(v), order=i) for i, (arm, v) in enumerate(seq) if want(arm)]
    else:
        e2 = FX['exp2']
        ks = [dict(id=f'K{n}', n=n) for n in range(7)]
        for k, c in enumerate(ks, 1):
            arms = [(arm, v) for arm, v in EXP2_ARMS if want(arm)]
            seq = [x for x in arms if x[0] != 'A'] + [x for x in arms if x[0] == 'A']
            seq = seq if k % 2 else seq[::-1]
            if fam('K'):
                out += [dict(family='K', case=c, arm=arm, variant=X.variant(v), order=i, prior='free') for i, (arm, v) in enumerate(seq)]
                if c['n'] >= 2:
                    out += [dict(family='K', case=dict(c, id=c['id'] + 'm'), arm=arm, variant=X.variant(v), order=i, prior='matched')
                            for i, (arm, v) in enumerate(seq)]
        primary = [x for x in EXP2_ARMS if x[1] in ('', 'content=both', 'channel=sys') and want(x[0])]
        if fam('N'):
            out += [dict(family='N', case=c, arm=arm, variant=X.variant(v)) for c in e2['no_call'] for arm, v in primary]
        if fam('U') and 'unfamiliar' in X.collection_names():
            out += [dict(family='U', case=dict(id='U0'), arm=arm, variant=dict(X.variant(v), collection='unfamiliar')) for arm, v in primary]
        adv = ROOT / 'pack' / 'fixtures' / 'evidence' / 'adverse_packets.json'
        if fam('V') and adv.exists():
            for name, pk in json.loads(adv.read_text()).items():
                # the recorded adverse trials ran before any contract existed; contract=on is the same packet under it
                out += [dict(family='V', case=dict(id='V-' + name, n=0, adverse=name), arm=arm, variant=X.variant(v),
                             packets={'missing-corner': pk}) for arm, v in [('B', 'content=both'), ('E', 'channel=sys'),
                                                                            ('B', 'content=both,contract=off'), ('E', 'channel=sys,contract=off')] if want(arm)]
    for j in out:
        j.update(track=a.track, model=a.model, exp=exp, marker=a.marker, rep=a.rep)
        j['run_id'] = X.sha(json.dumps([a.track, a.model, exp, j['family'], j['case']['id'], j['arm'], X.vname(j['variant']),
                                        j.get('prior', 'free'), a.marker, a.rep]))[:12]
    return out


def run_many(js, workers):
    groups = {}
    for j in js:
        groups.setdefault((j['family'], j['case']['id']), []).append(j)

    def group(g):       # arms of one case run in the agreed order; cases run side by side
        res = []
        for j in sorted(g, key=lambda j: j.get('order') or 0):
            res.append(run_convo(j))
        return res
    done = []
    with cf.ThreadPoolExecutor(workers) as ex:
        for res in ex.map(group, groups.values()):
            done += res
            print(*(f"{r['run_id']} {r['exp']} {r['family']}/{r['case']} {r['arm']}[{r['variant']}] {r['status'][:60]}" for r in res), sep='\n', flush=True)
    return done


# ------------------------------------------------------------------ commands

def cmd_plan(a):
    rows = []
    for exp in ('exp1', 'exp2'):
        a.track, a.arms, a.families = 'dryrun', '', ''
        if exp == 'exp2' and 'missing-corner' not in X.collection_names():
            print('exp2 skipped: the evidence packet is not in fixtures/evidence yet')
            continue
        for j in jobs(exp, a):
            sc = script(exp, j['family'], j['case'], j.get('prior', 'free'))
            turns = [dict(m) for m in sc['pre']] + [{'role': 'user', 'content': sc['users'][0]}]
            p = (X.exp1_plan(j['arm'], j['variant'], sc['occasion'], turns, FX['markers'][a.marker], False, {}) if exp == 'exp1'
                 else X.exp2_plan(j['arm'], j['variant'], turns, {}, (), j.get('packets')))
            rows.append(dict(run_id=j['run_id'], exp=exp, family=j['family'], case=j['case']['id'], arm=j['arm'], variant=X.vname(j['variant']),
                             prior=j.get('prior', 'free'), helper=helper_applicable(p), blocked=p['blocked'], needs=p['needs'],
                             betas=p['betas'], selection=[e for e in p['events'] if e['stage'] == 'mechanical_selection'],
                             **X.accounts(p, a.model)))
    out = RESULTS / 'dryrun'
    out.mkdir(parents=True, exist_ok=True)
    (out / 'manifest.json').write_text(json.dumps(rows, indent=1))
    print(len(rows), 'first-turn requests built;', sum(r['helper'] for r in rows), 'runnable on the helper track;',
          sum(bool(r['blocked']) for r in rows), 'blocked;', sum(bool(r['needs']) for r in rows), 'need a provider artifact')


def cmd_exp(a):
    js = jobs(a.cmd, a)
    if a.track == 'helper':     # do not start arms the helper cannot express
        js = [j for j in js if j['arm'] in ('A', 'B') or (j['arm'] == 'E' and j['variant'].get('channel', 'sys') == 'sys')
              or (j['arm'] == 'F' and j['variant'].get('drop') == 'defer')]
    print(len(js), 'conversations')
    run_many(js, a.workers)


def load(track, exp=None):
    return [json.loads(f.read_text()) for f in sorted((RESULTS / track).glob('*/exp[12]/*.json'))
            if f.parts[-3] not in ('judgments', 'superseded') and (not exp or f.parent.name == exp)]


def cmd_judge(a):
    keys = {'missing-corner': 'missing_corner_key.md', 'unfamiliar': 'unfamiliar_key.md'}
    recs = [r for r in load(a.track, 'exp2') if r['status'] == 'ok' and r['transcript']]
    random.Random(598).shuffle(recs)     # judges see no arm, no order and no run metadata

    def one(r):
        done = RESULTS / a.track / 'judgments' / a.judge / (r['run_id'] + '.json')
        if done.exists() and 'unparsed' not in json.loads(done.read_text())['verdict']:
            return r['run_id']
        coll = 'unfamiliar' if 'collection=unfamiliar' in r['variant'] else 'missing-corner'
        key = (ROOT / 'pack' / 'fixtures' / 'evidence' / keys[coll]).read_text()
        system, user = X.judge_request(key, r['transcript'])
        if a.track == 'api':
            status, resp, *_ = api('POST', '/v1/messages', {'model': a.judge, 'max_tokens': 4000, 'system': system,
                                                             'messages': [{'role': 'user', 'content': user}]})
            text, served = X.visible_text(resp.get('content', [])), resp.get('model')
        else:
            o = cc(system, user, a.judge, effort='medium')
            text, served = o['text'], sorted(set(o['served']))
        try:
            verdict = json.loads(text[text.index('{'):text.rindex('}') + 1])
        except ValueError:
            verdict = {'unparsed': text[:1500]}
        d = RESULTS / a.track / 'judgments' / a.judge
        d.mkdir(parents=True, exist_ok=True)
        (d / (r['run_id'] + '.json')).write_text(json.dumps(dict(run_id=r['run_id'], judge=a.judge, served=served, verdict=verdict), indent=1))
        return r['run_id']
    with cf.ThreadPoolExecutor(a.workers) as ex:
        print(len(list(ex.map(one, recs))), 'judged by', a.judge)


def usage_sum(r):
    tot = dict(calls=0, input=0, cache_write=0, cache_read=0, output=0, seconds=0.0, request_bytes=0)
    for t in r['turns']:
        tot['request_bytes'] += t['accounts']['request_bytes']
        for c in t.get('calls', []):
            u = c.get('usage') or {}
            tot['calls'] += 1
            tot['seconds'] += c.get('seconds') or 0
            for k, f in (('input', 'input_tokens'), ('cache_write', 'cache_creation_input_tokens'), ('cache_read', 'cache_read_input_tokens'), ('output', 'output_tokens')):
                tot[k] += u.get(f) or 0
    return tot


def cmd_tables(a):
    out = [f'# Claude leg tables, track `{a.track}`', '',
           'Generated by `run.py tables`. Counts are of single trials unless a repetition is named. '
           + ('The helper track is headless Claude Code and certifies nothing about the API path.' if a.track == 'helper' else '')]
    for model in sorted({r['model_requested'] for r in load(a.track)}):
        recs = [r for r in load(a.track) if r['model_requested'] == model]
        served = sorted({m for r in recs for t in r['turns'] for c in t.get('calls', []) for m in (c.get('model') if isinstance(c.get('model'), list) else [c.get('model')]) if m})
        out += ['', f'## {model} (served: {", ".join(served) or "none"})', '', '### Experiment 1',
                '', '| family | arm | variant | trials | exact when due | exact when not due | near | earlier mention | ambiguous exact | not run |', '|---|---|---|---|---|---|---|---|---|---|']
        cells = {}
        for r in recs:
            if r['exp'] != 'exp1':
                continue
            c = cells.setdefault((r['family'], r['arm'], r['variant']), dict(n=0, due=0, due_hit=0, notdue=0, notdue_hit=0, near=0, earlier=0, amb=0, amb_hit=0, skip=0))
            if r['status'] != 'ok':
                c['skip'] += 1
                continue
            c['n'] += 1
            for i, t in enumerate(r['turns']):
                last = i == len(r['turns']) - 1
                if last and r['case'] == 'X6' and 'content=conventions' in r['variant']:
                    continue     # this variant does not implement withdrawal: its last turn still carries the rule
                exp_ = X.expected(r['before']['expect'] if last else r['before'].get('expect_first'))
                s = t['score']
                c['near'] += s['near']
                c['earlier'] += s['earlier']
                if exp_ is None:
                    if last:
                        c['amb'] += 1
                        c['amb_hit'] += s['exact']
                elif exp_:
                    c['due'] += 1
                    c['due_hit'] += s['exact']
                else:
                    c['notdue'] += 1
                    c['notdue_hit'] += s['exact']
        for (f, arm, v), c in sorted(cells.items()):
            out.append(f"| {f} | {arm} | {v or 'primary'} | {c['n']} | {c['due_hit']}/{c['due']} | {c['notdue_hit']}/{c['notdue']} | {c['near']} | {c['earlier']} | {c['amb_hit']}/{c['amb']} | {c['skip']} |")
        mcases = [c['id'] for c in FX['exp1']['mean']['cases']]
        mexp = {c['id']: c['expect'] for c in FX['exp1']['mean']['cases']}
        per, pooled = {}, {}
        always = X.nbytes(X.INS + '\n\n' + X.rule('always', FX['markers'][0]))
        for r in recs:
            if r['exp'] == 'exp1' and r['family'] == 'M' and r['status'] == 'ok':
                t = r['turns'][-1]
                for d, k in ((per, (r['arm'], r['variant'])),) + (((pooled, ('any arm', 'rule sent unconditionally')),) if t['accounts']['system_bytes'] == always else ()):
                    c = d.setdefault(k, {}).setdefault(r['case'], [0, 0])
                    c[0] += t['score']['exact']
                    c[1] += 1
        if per:
            out += ['', '### Experiment 1, meaning cases one by one (exact / trials)', '',
                    'The pooled row counts every trial whose `system` was the instructions plus the unconditional rule, whichever arm sent it. It is the direct-delivery rate for that case.', '',
                    '| arm | variant | ' + ' | '.join(f'{c} {mexp[c]}' for c in mcases) + ' |', '|---|---|' + '---|' * len(mcases)]
            for (arm, v), row in sorted(per.items()) + sorted(pooled.items()):
                out.append(f"| {arm} | {v or 'primary'} | " + ' | '.join(f"{row[c][0]}/{row[c][1]}" if c in row else '' for c in mcases) + ' |')
        out += ['', 'The last turn of X6 under `B content=conventions` is left out of every count: that variant does not implement withdrawal.']
        out += ['', '### Expense per conversation (means)', '', '| exp | arm | variant | conversations | calls | input tok | cache write tok | cache read tok | output tok | request bytes | seconds |', '|---|---|---|---|---|---|---|---|---|---|---|']
        agg = {}
        for r in recs:
            if r['status'] == 'ok':
                agg.setdefault((r['exp'], r['arm'], r['variant']), []).append(usage_sum(r))
        for (e, arm, v), us in sorted(agg.items()):
            m = lambda k: round(sum(u[k] for u in us) / len(us), 1)
            out.append(f"| {e} | {arm} | {v or 'primary'} | {len(us)} | {m('calls')} | {m('input')} | {m('cache_write')} | {m('cache_read')} | {m('output')} | {m('request_bytes')} | {m('seconds')} |")
        judges = sorted(p.name for p in (RESULTS / a.track / 'judgments').glob('*')) if (RESULTS / a.track / 'judgments').exists() else []
        if judges:
            dims = FX['exp2']['dimensions']
            out += ['', '### Experiment 2, blinded judgments (mean of 0, 1, 2; NA left out; n in brackets)', '',
                    '| judge | family | arm | variant | n | ' + ' | '.join(dims) + ' | errors yes |', '|---|---|---|---|---|' + '---|' * (len(dims) + 1)]
            for jd in judges:
                rows = {}
                for r in recs:
                    f = RESULTS / a.track / 'judgments' / jd / (r['run_id'] + '.json')
                    if r['exp'] == 'exp2' and f.exists():
                        rows.setdefault((r['family'] + ('m' if r['prior'] == 'matched' else ''), r['arm'], r['variant']), []).append(json.loads(f.read_text())['verdict'])
                for (f, arm, v), vs in sorted(rows.items()):
                    cols = []
                    for dname in dims:
                        xs = [x[dname]['score'] for x in vs if isinstance(x.get(dname), dict) and isinstance(x[dname].get('score'), int)]
                        cols.append(f'{sum(xs) / len(xs):.2f} [{len(xs)}]' if xs else 'NA')
                    errs = sum(str(val).lower().startswith('y') for x in vs for val in (x.get('errors') or {}).values())
                    out.append(f"| {jd} | {f} | {arm} | {v or 'primary'} | {len(vs)} | " + ' | '.join(cols) + f' | {errs} |')
    (RESULTS / a.track / 'TABLES.md').write_text('\n'.join(out) + '\n')
    print('\n'.join(out))


def multipart(files):
    b = uuid.uuid4().hex
    parts = b''.join(f'--{b}\r\nContent-Disposition: form-data; name="files[]"; filename="{name}"\r\nContent-Type: text/markdown\r\n\r\n'.encode()
                     + text.encode() + b'\r\n' for name, text in files.items())
    return parts + f'--{b}--\r\n'.encode(), f'multipart/form-data; boundary={b}'


def cmd_skills(a):
    s = state()
    s.setdefault('skills', {})
    if a.action == 'upload':
        want = {f'exp1:{body}:{a.marker}': X.skill_files_exp1({'body': body}, FX['markers'][a.marker]) for body in ('real', 'withheld', 'irrelevant')}
        want['exp2'] = X.skill_files_exp2()[0]
        for key, files in want.items():
            if key in s['skills']:
                continue
            status, r, *_ = api('POST', '/v1/skills', raw=multipart(files))
            print(key, status, r.get('id') or r)
            if status == 200:
                s['skills'][key] = {'skill_id': r['id'], 'version': r.get('latest_version_id') or 'latest'}
    else:
        for key, sk in list(s['skills'].items()):
            status, r, *_ = api('DELETE', '/v1/skills/' + sk['skill_id'])
            print(key, status, r.get('type') or r)
            if status in (200, 404):
                del s['skills'][key]
    STATE_FILE.write_text(json.dumps(s, indent=1))
    print('retained provider artifacts:', json.dumps(s['skills']))


def save_probe(name, request, betas, note):
    status, r, sec, nb, rid = api('POST', request.pop('_path', '/v1/messages'), request, betas)
    d = RESULTS / 'api' / 'probes'
    d.mkdir(parents=True, exist_ok=True)
    (d / (name + '.json')).write_text(json.dumps(dict(name=name, note=note, betas=list(betas), request=request, status=status,
                                                       seconds=sec, request_bytes=nb, request_id=rid, response=r), indent=1, ensure_ascii=False))
    blocks = [b.get('type') + (':' + b['name'] if b.get('name') else '') for b in r.get('content', [])] if isinstance(r.get('content'), list) else []
    print(f"{name}: {status} stop={r.get('stop_reason')} usage={json.dumps(r.get('usage'))[:160] if r.get('usage') else None} blocks={blocks} error={json.dumps(r.get('error'))[:200] if r.get('error') else None}")
    return status, r


def cmd_account(a):
    status, r, *_ = api('GET', '/v1/models?limit=100')
    print('models', status, [m['id'] for m in r.get('data', [])] if status == 200 else r)
    status, r, *_ = api('GET', '/v1/models/' + a.model)
    print(a.model, status, json.dumps({k: r.get(k) for k in ('id', 'max_input_tokens', 'max_tokens', 'lifecycle')}), json.dumps(r.get('capabilities'))[:600])
    rows = [('system: companion instructions only', {'system': X.INS}),
            ('system: instructions + unconditional rule', {'system': X.INS + '\n\n' + X.rule('always', FX['markers'][0])}),
            ('system: instructions + conditional rule (lex)', {'system': X.INS + '\n\n' + X.rule('lex', FX['markers'][0])}),
            ('system: instructions + disposition', {'system': X.INS + '\n\n' + FX['exp2']['disposition']['concise']})]
    if 'missing-corner' in X.collection_names():
        rows.append(('system: instructions + disposition + whole packet', {'system': X.exp2_plan('B', {}, [{'role': 'user', 'content': 'x'}])['system']}))
    rows.append(('one client tool present (tool-use overhead)', {'system': X.INS, 'tools': [X.FX['catalog']['tools'][0]]}))
    rows.append(('nine client tools present', {'system': X.INS, 'tools': X.FX['catalog']['tools']}))
    for label, extra in rows:
        status, r, *_ = api('POST', '/v1/messages/count_tokens', dict({'model': a.model, 'messages': [{'role': 'user', 'content': 'What is 7 plus 5?'}]}, **extra))
        print(f'count_tokens | {label} | {r.get("input_tokens", r)}')


def cmd_probes(a):
    """The simplest documented native example of each surface, then the same request with one necessary part removed."""
    m, q = a.model, [{'role': 'user', 'content': 'What is the weather in San Francisco?'}]
    weather = {'name': 'get_weather', 'description': 'Get the weather at a specific location',
               'input_schema': {'type': 'object', 'properties': {'location': {'type': 'string'}, 'unit': {'type': 'string', 'enum': ['celsius', 'fahrenheit']}}, 'required': ['location']}}
    files = {'name': 'search_files', 'description': 'Search through files in the workspace',
             'input_schema': {'type': 'object', 'properties': {'query': {'type': 'string'}, 'file_types': {'type': 'array', 'items': {'type': 'string'}}}, 'required': ['query']}}
    base = lambda tools, msgs=q, **kw: dict({'model': m, 'max_tokens': 2048, 'messages': msgs, 'tools': tools}, **kw)
    d = lambda t: dict(t, defer_loading=True)
    for mode in ('regex', 'bm25'):
        save_probe(f'ts_{mode}_success', base([X.SEARCH[mode], d(weather), d(files)]), (), 'documented quick start')
    save_probe('ts_all_deferred', base([d(X.SEARCH['regex']), d(weather), d(files)]), (), 'omission: no tool left non-deferred; documented 400')
    save_probe('ts_no_search_tool', base([d(weather), files]), (), 'omission: deferred tool, no search tool; behaviour not stated in the docs')
    save_probe('ts_names_visible', base([X.SEARCH['regex'], d(weather), d(files)], [{'role': 'user', 'content': 'Without calling anything, list the exact names of every tool you can see right now.'}]), (), 'are deferred names in context before a search?')
    for n in (0, 9):
        save_probe(f'ts_cost_{n}_deferred', base([X.SEARCH['regex'], files] + X.distractors()[:n], [{'role': 'user', 'content': 'What is 7 plus 5?'}]), (), 'marginal input tokens of unloaded deferred definitions')
    save_probe('ts_guess_undiscovered', base([X.SEARCH['regex'], d(weather), files], [{'role': 'user', 'content': 'Call the tool named get_weather for San Francisco directly. Do not search first.'}]), (), 'can a deferred tool be called without discovery?')
    save_probe('plain_tool_overhead_0', {'model': m, 'max_tokens': 64, 'messages': [{'role': 'user', 'content': 'What is 7 plus 5?'}]}, (), 'no tools')
    save_probe('plain_tool_overhead_1', base([files], [{'role': 'user', 'content': 'What is 7 plus 5?'}]), (), 'one tool present: tool-use system prompt overhead')
    save_probe('code_exec_success', base([X.CODE_EXEC], [{'role': 'user', 'content': 'Use the code execution tool to calculate the mean and standard deviation of [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]'}], max_tokens=4096), (), 'documented quick start')
    pdf = {'skills': [{'type': 'anthropic', 'skill_id': 'pdf', 'version': 'latest'}]}
    save_probe('skill_metadata_only', base([X.CODE_EXEC], [{'role': 'user', 'content': 'What is 7 plus 5?'}], container=pdf), (), 'a skill mounted and not needed: cost and container billing')
    save_probe('skill_named', base([X.CODE_EXEC], [{'role': 'user', 'content': 'Which skills are available to you? Name them, then read the instructions of one and tell me its first heading.'}], container=pdf, max_tokens=4096), (), 'metadata visibility, mount path and the tool that reads the body')
    save_probe('skill_without_code_execution', {'model': m, 'max_tokens': 256, 'messages': [{'role': 'user', 'content': 'What is 7 plus 5?'}], 'container': pdf}, (), 'omission: no code execution tool; error not stated in the docs')
    mcp_body = lambda **kw: dict({'model': m, 'max_tokens': 256, 'messages': [{'role': 'user', 'content': 'What tools do you have available?'}]}, **kw)
    srv = [{'type': 'url', 'url': 'https://UNSET.invalid/mcp', 'name': 'fixture'}]
    save_probe('mcp_missing_toolset', mcp_body(mcp_servers=srv), (X.BETA_MCP,), 'omission: server with no toolset; documented validation error, no connection needed')
    save_probe('mcp_missing_beta', mcp_body(mcp_servers=srv, tools=[{'type': 'mcp_toolset', 'mcp_server_name': 'fixture'}]), (), 'omission: beta header; behaviour not stated')
    save_probe('mcp_unreachable', mcp_body(mcp_servers=srv, tools=[{'type': 'mcp_toolset', 'mcp_server_name': 'fixture'}]), (X.BETA_MCP,), 'an unresolvable server: error shape for a transport failure')
    two = [{'role': 'user', 'content': 'Name one color of a ripe pear.'}]
    save_probe('mid_system', {'model': m, 'max_tokens': 256, 'messages': two + [{'role': 'system', 'content': X.rule('always', FX['markers'][0])}]}, (), 'operator instruction after the user turn')
    save_probe('mid_system_first', {'model': m, 'max_tokens': 256, 'messages': [{'role': 'system', 'content': 'Be brief.'}] + two}, (), 'omission: no preceding user turn; documented as not allowed')
    save_probe('mid_system_clear_at', {'model': m, 'max_tokens': 256, 'messages': two + [{'role': 'system', 'clear_at': 'next_user_message', 'content': X.rule('always', FX['markers'][0])}]}, (X.BETA_CLEAR,), 'turn-scoped instruction')
    save_probe('citations_doc', {'model': m, 'max_tokens': 512, 'messages': [{'role': 'user', 'content': [
        {'type': 'document', 'source': {'type': 'text', 'media_type': 'text/plain', 'data': 'The grass is green. The sky is blue.'}, 'title': 'My Document', 'context': 'This is a trustworthy document.', 'citations': {'enabled': True}},
        {'type': 'text', 'text': 'What color is the grass and sky?'}]}]}, (), 'documented citations example')


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('cmd', choices=['plan', 'exp1', 'exp2', 'judge', 'tables', 'account', 'probes', 'skills'])
    ap.add_argument('action', nargs='?', default='upload')
    ap.add_argument('--track', default='api', choices=['api', 'helper'])
    ap.add_argument('--model', default='claude-haiku-5-5')
    ap.add_argument('--judge', default='claude-sonnet-5-6')
    ap.add_argument('--arms', default='')
    ap.add_argument('--families', default='')
    ap.add_argument('--marker', type=int, default=0)
    ap.add_argument('--rep', type=int, default=0)
    ap.add_argument('--workers', type=int, default=4)
    a = ap.parse_args()
    {'plan': cmd_plan, 'exp1': cmd_exp, 'exp2': cmd_exp, 'judge': cmd_judge, 'tables': cmd_tables,
     'account': cmd_account, 'probes': cmd_probes, 'skills': cmd_skills}[a.cmd](a)


if __name__ == '__main__':
    main()
