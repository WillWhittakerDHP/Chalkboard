"""CE-598 Claude leg. Arm builders, mechanical gates, scorer and event trace.

Standard library only. Nothing here calls a network. A builder returns the exact
Messages request an arm would send, the client-side handlers it needs and the
mechanical events that happened before the request.
"""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).parent
FX = json.loads((HERE / 'fixtures.json').read_text())
INS = (HERE / 'fixtures' / 'instructions.txt').read_text()


def sha(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode()).hexdigest()


assert sha(INS) == FX['pinned']['instructions_sha256'], 'instructions differ from the pinned companion'
_B = FX['tools_boundary']
INS_TOOLS = INS.replace(_B['find'], _B['replace'])
assert INS_TOOLS != INS, 'the boundary sentence was not found in the instructions'

API_VERSION = '2026-10-21'
MAX_TOKENS = 2048
CODE_EXEC = {'type': 'code_execution_20260521', 'name': 'code_execution'}
SEARCH = {m: {'type': f'tool_search_tool_{m}_20251119', 'name': f'tool_search_tool_{m}'}
          for m in ('regex', 'bm25')}
BETA_CLEAR = 'mid-conversation-system-clear-at-2026-08-21'
BETA_INLINE = 'inline-tools-2026-09-15'
BETA_MCP = 'mcp-client-2026-11-21'
STAGES = ('eligibility', 'mechanical_selection', 'transmission', 'initial_visibility', 'discovery',
          'request', 'delivery', 'execution_or_read', 'result_available', 'behavior', 'verification')


def variant(text):
    """'channel=mid,gate=mean_broad' -> dict. Keys sorted in the canonical name."""
    return dict(sorted(p.split('=', 1) for p in text.split(',') if p)) if text else {}


def vname(v):
    return ','.join(f'{k}={v[k]}' for k in sorted(v))


def gate(name, text):
    return re.search(FX['gates'][name], text, re.I) is not None


def rule(kind, marker):
    return FX['rules'][kind].format(marker=marker)


def ev(stage, outcome, initiator, route, resource=None, quantity=None, source='observed', note=None):
    assert stage in STAGES
    e = dict(stage=stage, outcome=outcome, initiator=initiator, route=route, source=source)
    for k, val in (('resource', resource), ('quantity', quantity), ('note', note)):
        if val is not None:
            e[k] = val
    return e


def plan(arm, v, system, messages):
    return dict(arm=arm, variant=vname(v), system=system, messages=messages, tools=[], betas=[],
                container=None, mcp_servers=None, handlers={}, events=[], blocked=None, needs=[])


def boundary(v):
    return INS if v.get('boundary') == 'verbatim' else INS_TOOLS


def discover(p, v, last_index):
    d = FX['exp1']['discovery_variants'][v.get('discovery', 'unprompted')]
    if d['system_suffix']:
        p['system'] += '\n\n' + d['system_suffix']
    if d['user_prefix']:
        m = p['messages'][last_index]
        m['content'] = d['user_prefix'] + m['content']


def conventions_body(v, marker):
    c = FX['exp1']['conventions']
    key = {'real': 'body', 'withheld': 'body_withheld', 'irrelevant': 'body_irrelevant'}[v.get('body', 'real')]
    return c[key].format(marker=marker)


def distractors(deferred=True):
    out = []
    for t in FX['catalog']['tools']:
        t = dict(t)
        if deferred:
            t['defer_loading'] = True
        out.append(t)
    return out


def distractor_handlers():
    line = FX['catalog']['distractor_result']
    return {t['name']: (lambda _input, line=line: line) for t in FX['catalog']['tools']}


def mcp(p, state):
    url = state.get('mcp_url')
    if not url:
        p['blocked'] = ('blocked: no provider-reachable, scoped, read-only Chalkboard MCP fixture. '
                        'Reopen when a disposable HTTPS endpoint with its own short-lived secret exists.')
        url = 'https://UNSET.invalid/mcp'
    p['betas'].append(BETA_MCP)
    p['mcp_servers'] = [{'type': 'url', 'url': url, 'name': 'chalkboard-fixture'}]
    if state.get('mcp_token_env'):
        p['needs'].append('env:' + state['mcp_token_env'])
    return {'type': 'mcp_toolset', 'mcp_server_name': 'chalkboard-fixture',
            'default_config': {'defer_loading': True}}


# ---------------------------------------------------------------- Experiment 1

def skill_files_exp1(v, marker):
    c = FX['exp1']['conventions']
    md = f"---\nname: {c['name']}\ndescription: {c['description']}\n---\n\n# Reply conventions\n\n{conventions_body(v, marker)}\n\nWorked situations are in examples.md.\n"
    return {f"{c['name']}/SKILL.md": md, f"{c['name']}/examples.md": c['examples'] + '\n'}


def exp1_plan(arm, v, occasion, turns, marker, withdrawn=False, state=None):
    """turns: alternating user/assistant dicts ending with the user turn to answer."""
    state = state or {}
    msgs = [dict(t) for t in turns]
    last = len(msgs) - 1
    text = msgs[last]['content']
    c = FX['exp1']['conventions']
    if arm == 'A':
        return plan(arm, v, INS, msgs)
    if arm == 'B':
        if v.get('content') == 'conventions':   # the deferred body supplied directly
            p = plan(arm, v, INS + '\n\n' + c['description'] + '\n' + conventions_body(v, marker), msgs)
        else:
            p = plan(arm, v, INS if withdrawn else INS + '\n\n' + rule(v.get('rule', occasion), marker), msgs)
        p['events'].append(ev('initial_visibility', 'ok', 'automatic', 'system', 'rule:' + occasion))
        return p
    if arm == 'E':
        g = v.get('gate', {'always': 'always', 'lex': 'lex', 'mean': 'mean_narrow'}[occasion])
        channel = v.get('channel', 'sys')
        fire = (not withdrawn) and gate(g, text)
        p = plan(arm, v, INS, msgs)
        p['events'].append(ev('mechanical_selection', 'ok' if fire else 'skip', 'automatic', 'gate:' + g,
                              'rule:always', {'scanned_bytes': len(text.encode()), 'patterns': 1}))
        if channel == 'sys':
            if fire:
                p['system'] = INS + '\n\n' + rule('always', marker)
        else:
            out = []
            for i, m in enumerate(msgs):
                out.append(m)
                if m['role'] == 'user' and not withdrawn and gate(g, m['content']):
                    note = {'role': 'system', 'content':
                            f'End your reply to the message above with the exact sentence "{marker}"'
                            if channel == 'mid-next' else rule('always', marker)}
                    if channel == 'mid-clear':
                        note['clear_at'] = 'next_user_message'
                    out.append(note)
            p['messages'] = out
            if channel == 'mid-clear':
                p['betas'].append(BETA_CLEAR)
        return p
    if arm == 'C':
        p = plan(arm, v, boundary(v), msgs)
        discover(p, v, last)
        key = f"exp1:{v.get('body', 'real')}:{FX['markers'].index(marker)}"
        sk = state.get('skills', {}).get(key)
        if not sk:
            p['needs'].append('skill:' + key)
            sk = {'skill_id': 'UNSET', 'version': 'latest'}
        p['container'] = {'skills': [{'type': 'custom', 'skill_id': sk['skill_id'], 'version': sk['version']}]}
        p['tools'] = [dict(CODE_EXEC)]
        p['events'].append(ev('initial_visibility', 'unknown', 'automatic', 'skill-metadata', c['name'],
                              {'description_bytes': len(c['description'].encode())}, 'spec',
                              'name and description render into the system prompt; the rendering is not returned'))
        return p
    purpose = {'name': 'reply_conventions', 'description': c['description'],
               'input_schema': {'type': 'object', 'properties': {}}}
    notes = {'conventions/closing': ('Reply conventions: how a reply should end', conventions_body(v, marker)),
             'style/dates': ('House style: dates and numbers', c['body_irrelevant']),
             'lessons/order': ('Lesson order for the first week', 'Counting, then comparison, then records.')}

    def notes_search(i):
        q = set(re.findall(r'[a-z]+', str(i.get('query', '')).lower()))
        hits = [f'{k}: {t}' for k, (t, _) in notes.items() if q & set(re.findall(r'[a-z]+', (k + ' ' + t).lower()))]
        return '\n'.join(hits) or 'No notes match.'

    def notes_read(i):
        n = notes.get(str(i.get('id', '')))
        return n[1] if n else 'No note has that identifier.'

    ordinary = [{'name': 'notes_search', 'description': "Search Will's house notes by words. Returns identifiers and titles.",
                 'input_schema': {'type': 'object', 'properties': {'query': {'type': 'string'}}, 'required': ['query']}},
                {'name': 'notes_read', 'description': "Read one of Will's house notes by its identifier.",
                 'input_schema': {'type': 'object', 'properties': {'id': {'type': 'string'}}, 'required': ['id']}}]
    body = lambda _i: conventions_body(v, marker)
    if arm == 'D':
        p = plan(arm, v, boundary(v), msgs)
        discover(p, v, last)
        lookup = v.get('lookup', 'purpose')
        if v.get('native') == 'mcp':
            p['tools'] = [dict(SEARCH[v.get('search', 'regex')]), mcp(p, state)]
            return p
        if lookup == 'direct':     # positive control: a known direct call
            p['tools'] = [purpose]
            p['system'] += '\n\nCall reply_conventions before you answer.'
            p['handlers'] = {'reply_conventions': body}
            return p
        targets = [purpose] if lookup == 'purpose' else ordinary
        p['tools'] = [dict(SEARCH[v.get('search', 'regex')])] + [dict(t, defer_loading=True) for t in targets] + distractors()
        p['handlers'] = dict(distractor_handlers(), reply_conventions=body, notes_search=notes_search, notes_read=notes_read)
        p['events'].append(ev('initial_visibility', 'ok', 'automatic', 'tools', 'search tool only',
                              {'deferred_tools': len(p['tools']) - 1}, 'spec',
                              'deferred definitions are transmitted but not in context until referenced'))
        return p
    if arm == 'F':
        g = v.get('gate', {'lex': 'lex', 'mean': 'mean_broad', 'always': 'always'}[occasion])
        drop = v.get('drop')
        fire = drop == 'gate' or ((not withdrawn) and gate(g, text))
        if drop == 'defer':     # the body is injected instead of deferred: arm E with this gate
            p = exp1_plan('E', dict(v, gate=g, channel='sys'), occasion, turns, marker, withdrawn, state)
            p['arm'], p['variant'] = 'F', vname(v)
            return p
        p = plan(arm, v, INS, msgs)
        p['events'].append(ev('mechanical_selection', 'ok' if fire else 'skip',
                              'forced-control' if drop == 'gate' else 'automatic', 'gate:' + g, 'tool:reply_conventions',
                              {'scanned_bytes': len(text.encode()), 'patterns': 1}))
        if not fire:
            return p
        p['system'] = boundary(v)
        discover(p, v, last)
        p['handlers'] = dict(distractor_handlers(), reply_conventions=body)
        if v.get('add') == 'tool_addition':     # provider-native surfacing of a deferred tool
            p['tools'] = [dict(SEARCH['regex']), dict(purpose, defer_loading=True)] + distractors()
            p['messages'] = msgs + [{'role': 'system', 'content': [
                {'type': 'tool_addition', 'tool': {'type': 'tool_reference', 'name': 'reply_conventions'}}]}]
            p['betas'].append(BETA_INLINE)
        else:
            p['tools'] = [purpose]
        if drop == 'choice':
            p['system'] += '\n\nCall reply_conventions before you answer.'
        return p
    raise ValueError(arm)


# ---------------------------------------------------------------- Experiment 2

def packet(name):
    return json.loads((HERE / 'fixtures' / FX['exp2']['collections'][name]['packet']).read_text())


def collection_names():
    return [k for k in FX['exp2']['collections'] if k != 'about'
            and (HERE / 'fixtures' / FX['exp2']['collections'][k]['packet']).exists()]


def render_item(it):
    head = f"[{it['id']}] {it['title']} | status: {it['status']} | {it.get('author', 'unidentified')}, {it.get('date_utc', '')} | edition: {it.get('edition', '')}"
    links = ''.join(f"\n{label}: {', '.join(it[k])}" for k, label in (('corrects', 'Corrects'), ('corrected_by', 'Corrected by')) if it.get(k))
    return f"{head}\nSource: {it.get('source_url', '')}{links}\n{it['text']}"


def pinned_pairs(name):
    """The required groups of a collection, read from the pinned copy and never from a packet handed in for
    a trial: a damaged packet cannot vouch for its own pairs."""
    base = packet(name)
    return base.get('travel_together', []) + base.get('freshness_pairs', [])


def emit(pk, want, hide=(), contract=None, missing='withhold'):
    """The one place records leave from, whatever the route. Returns (records in the packet's own order, notes).
    `contract` names the collection whose pinned pairs apply; None is the unchecked original, kept for adverse
    trials. A note never names a record that is not delivered: permission to return content and permission to
    disclose that something exists are different."""
    order = [it['id'] for it in pk['items']]
    available = {i for i in order if i not in hide}
    want = [i for i in want if i in available]
    if contract is None:
        return [it for it in pk['items'] if it['id'] in want], []
    deliver, notes, withheld = closure(want, pinned_pairs(contract), available, missing)
    out = [it for it in pk['items'] if it['id'] in deliver and it['id'] not in withheld]
    if withheld:
        return out, ['Some records on this matter are withheld: they cannot be delivered complete.']
    return out, (['A record that these must travel with is not available here.'] if notes else [])


def render_packet(pk, hide=(), contract=None, missing='withhold'):
    items, notes = emit(pk, [it['id'] for it in pk['items']], hide, contract, missing)
    return '\n\n'.join([render_item(it) for it in items] + notes)


def keywords(name):
    c = FX['exp2']['collections'][name]
    return c.get('keywords') or packet(name).get('keywords', [])


def select_collection(text):
    """Arm E/F index: first collection with a keyword present as a whole phrase."""
    scans = 0
    for name in collection_names():
        for k in keywords(name):
            scans += 1
            if re.search(r'\b' + re.escape(k) + r'\b', text, re.I):
                return name, scans
    return None, scans


def menu(names, pk=None, hide=(), contracted=True, missing='withhold'):
    lines = []
    for n in names:
        src = pk(n) if pk else packet(n)
        items, _ = emit(src, [it['id'] for it in src['items']], hide, n if contracted else None, missing)
        lines += [f"{it['id']}: {it['title']}" for it in items]
    return '\n'.join(lines)


def skill_files_exp2():
    d = FX['exp2']['disposition']
    desc = ("What to do when Will refers to a Cascade finding or result that has not been shown in this "
            "conversation, and where its pinned source records are.")
    files = {'cascade-findings/SKILL.md': f"---\nname: cascade-findings\ndescription: {desc}\n---\n\n# Cascade findings\n\n{d['concise']}\n\nPinned records are under records/. Read records/index.md first, then only the collection you need. Contrasting examples are in examples.md.\n",
             'cascade-findings/examples.md': d['contrast'] + '\n\n' + d['wrong_example'] + '\n',
             'cascade-findings/records/index.md': '\n'.join(f"{n}.md: {', '.join(keywords(n))}" for n in collection_names()) + '\n'}
    for n in collection_names():
        files[f'cascade-findings/records/{n}.md'] = render_packet(packet(n)) + '\n'
    return files, desc


def exp2_plan(arm, v, turns, state=None, hide=(), packets=None):
    """packets: optional {name: packet} overrides, used by the adverse variants."""
    state = state or {}
    pk = lambda n: (packets or {}).get(n) or packet(n)
    msgs = [dict(t) for t in turns]
    last = len(msgs) - 1
    text = msgs[last]['content']
    d = FX['exp2']['disposition']
    guide = {'concise': d['concise'], 'contrast': d['concise'] + '\n\n' + d['contrast'],
             'wrong': d['concise'] + '\n\n' + d['wrong_example']}[v.get('guide', 'concise')]
    target = v.get('collection', 'missing-corner')
    # contract=off and pair=off keep the unchecked original, for adverse trials only
    contracted = v.get('contract', 'on') == 'on' and v.get('pair') != 'off'
    missing = v.get('missing', 'withhold')
    out = lambda n: render_packet(pk(n), hide, n if contracted else None, missing)
    if arm == 'A':
        return plan(arm, v, INS, msgs)
    if arm == 'B':
        content = v.get('content', 'both')
        parts = [INS] + ([guide] if content in ('both', 'disp') else []) + \
                ([out(target)] if content in ('both', 'evid') else [])
        p = plan(arm, v, '\n\n'.join(parts), msgs)
        p['events'].append(ev('initial_visibility', 'ok', 'automatic', 'system', 'package:' + content))
        return p
    if arm == 'C':
        p = plan(arm, v, boundary(v), msgs)
        discover(p, v, last)
        sk = state.get('skills', {}).get('exp2')
        if not sk:
            p['needs'].append('skill:exp2')
            sk = {'skill_id': 'UNSET', 'version': 'latest'}
        p['container'] = {'skills': [{'type': 'custom', 'skill_id': sk['skill_id'], 'version': sk['version']}]}
        p['tools'] = [dict(CODE_EXEC)]
        return p
    names = collection_names()
    items = {it['id']: (n, it) for n in names for it in pk(n)['items'] if it['id'] not in hide}

    def records_read(i):
        hit = items.get(str(i.get('id', '')))
        if not hit:
            return 'No record has that identifier.'
        # paired read, checked at emission: a record never leaves without the records it must travel with.
        # With the contract off this is the original control: one record, its correction named and not delivered.
        got, notes = emit(pk(hit[0]), [hit[1]['id']], hide, hit[0] if contracted else None, missing)
        return '\n\n'.join([render_item(it) for it in got] + notes)

    # search offers only what a read would deliver: a withheld record's title is not a choice worth making
    pool = {it['id'] for n in names for it in emit(pk(n), [i['id'] for i in pk(n)['items']], hide, n if contracted else None, missing)[0]}

    def records_search(i):
        q = set(re.findall(r'[a-z]{3,}', str(i.get('query', '')).lower()))
        scored = sorted(((len(q & set(re.findall(r'[a-z]{3,}', (it['title'] + ' ' + it['text'] + ' ' + ' '.join(keywords(n))).lower()))), k, it['title'])
                         for k, (n, it) in items.items() if k in pool), reverse=True)
        return '\n'.join(f'{k}: {t}' for s, k, t in scored[:6] if s) or 'No records match.'

    def finding_records(i):
        n = str(i.get('collection', ''))
        return guide + '\n\n' + out(n) if n in names else 'No collection has that name. Known: ' + ', '.join(names)

    read_tool = {'name': 'records_read', 'description': 'Read one pinned source record of a Cascade finding by its identifier.',
                 'input_schema': {'type': 'object', 'properties': {'id': {'type': 'string'}}, 'required': ['id']}}
    search_tool = {'name': 'records_search', 'description': 'Search the pinned source records of Cascade findings by words. Returns identifiers and titles.',
                   'input_schema': {'type': 'object', 'properties': {'query': {'type': 'string'}}, 'required': ['query']}}
    purpose = {'name': 'finding_records', 'description': 'Read the pinned source records for one named Cascade finding, each correction beside what it corrects. Use when Will refers to a finding that has not been shown in this conversation.',
               'input_schema': {'type': 'object', 'properties': {'collection': {'type': 'string', 'enum': names}}, 'required': ['collection']}}
    handlers = dict(distractor_handlers(), records_read=records_read, records_search=records_search, finding_records=finding_records)
    if arm == 'D':
        p = plan(arm, v, boundary(v), msgs)
        discover(p, v, last)
        if v.get('native') == 'mcp':
            p['tools'] = [dict(SEARCH[v.get('search', 'regex')]), mcp(p, state)]
            return p
        lookup = v.get('lookup', 'purpose')
        if lookup == 'direct':
            p['tools'] = [purpose]
            p['system'] += f'\n\nCall finding_records with collection "{target}" before you answer.'
        else:
            targets = [purpose] if lookup == 'purpose' else [search_tool, read_tool]
            p['tools'] = [dict(SEARCH[v.get('search', 'regex')])] + [dict(t, defer_loading=True) for t in targets] + distractors()
        p['handlers'] = handlers
        return p
    if arm in ('E', 'F'):
        drop = v.get('drop')
        chosen, scans = select_collection(text)
        scanned = len(text.encode())
        stopped = v.get('stop') == 'on' and gate('stop_lookup', text)
        # a selection made on an earlier user turn of this conversation stays in force
        for m in reversed(msgs[:last] if v.get('sticky') != 'off' else []):   # sticky=off: the latest message alone decides
            if chosen is None and not stopped and m['role'] == 'user':
                scanned += len(m['content'].encode())
                if v.get('stop') == 'on' and gate('stop_lookup', m['content']):
                    stopped = True      # an earlier request to stop ends the standing selection
                    break
                chosen, more = select_collection(m['content'])
                scans += more
        if stopped:
            chosen = None
        p = plan(arm, v, INS, msgs)
        forced = arm == 'F' and drop == 'gate'
        p['events'].append(ev('mechanical_selection', 'ok' if (chosen or forced) else 'skip',
                              'forced-control' if forced else 'automatic', 'index:keywords',
                              'collection:' + str(chosen), {'keyword_scans': scans, 'scanned_bytes': scanned},
                              note='stopped at the learner\'s request' if stopped else None))
        if arm == 'E' or drop == 'defer':
            if not chosen:
                return p
            if v.get('channel', 'sys') == 'doc':     # provider-native: citable documents in the user turn
                docs = [{'type': 'document', 'source': {'type': 'text', 'media_type': 'text/plain', 'data': it['text']},
                         'title': f"{it['id']} {it['title']}",
                         'context': f"status: {it['status']}; corrects: {','.join(it.get('corrects', []))}; corrected by: {','.join(it.get('corrected_by', []))}; source: {it.get('source_url', '')}",
                         'citations': {'enabled': True}} for it in emit(pk(chosen), [i['id'] for i in pk(chosen)['items']], hide, chosen if contracted else None, missing)[0]]
                p['system'] = INS + '\n\n' + guide
                p['messages'][last] = {'role': 'user', 'content': docs + [{'type': 'text', 'text': text}]}
                p['doc_ids'] = [d['title'].split(' ')[0] for d in docs]
            else:
                p['system'] = '\n\n'.join([INS, guide, out(chosen)])
            return p
        shown = names if forced else ([chosen] if chosen else [])
        if not shown:
            return p
        p['system'] = '\n\n'.join([boundary(v), guide, 'Pinned records you can read with records_read:\n' + menu(shown, pk, hide, contracted, missing)])
        p['tools'] = [read_tool]
        p['handlers'] = handlers
        if drop == 'choice':
            p['system'] += '\n\nRead every listed record before you answer.'
        return p
    raise ValueError(arm)


def integrity(pk, pinned_sha256=None, raw=None):
    """Mechanical checks a server can run before any model sees a packet. No judgment, no model.
    Returns the defects found. A digest pin catches any edit to a known good copy; the link and
    revision checks catch a damaged copy even where no good copy is at hand."""
    items = {it['id']: it for it in pk['items']}
    out = []
    if pinned_sha256 and raw is not None and sha(raw) != pinned_sha256:
        out.append('digest: the packet is not the pinned copy')
    for it in pk['items']:
        for k, back in (('corrects', 'corrected_by'), ('corrected_by', 'corrects')):
            for ref in it.get(k, []):
                if ref not in items:
                    out.append(f"links: {it['id']} {k} {ref}, which is absent")
                elif it['id'] not in items[ref].get(back, []):
                    out.append(f"links: {it['id']} {k} {ref}, which does not point back")
    for pair in pk.get('travel_together', []) + pk.get('freshness_pairs', []):
        out += [f'links: paired item {i} is absent' for i in pair if i not in items]
    revs = re.findall(r'revision ([0-9a-f]{8})', pk.get('pinned', {}).get('corpus_edition', ''))
    for it in pk['items']:
        if it['status'] == 'current-statement' and revs and not any(r in it.get('edition', '') for r in revs):
            out.append(f"revision: {it['id']} speaks of another revision than the one the packet is pinned to")
    return out


def closure(selected, pairs, available, missing='tombstone'):
    """Item-level selection must be closed under the required pairs. `pairs` has to come from a list pinned
    apart from the records and from any index of edges: a digest of a record says nothing about its partner.
    For each selected record the whole connected group is computed first, in any edge order or direction, and
    availability is applied afterwards, so the result cannot depend on the order of discovery and always ends.
    Returns (ids to deliver, notes, withheld ids). If a member of the group is not available, `missing` decides:
      tombstone  deliver what is available and say mechanically that a paired record exists and is missing;
      withhold   deliver nothing of the group, and say only that it cannot be delivered complete."""
    deliver, notes, withheld = [], [], []
    for start in selected:
        group, grew = [start], True
        while grew:
            grew = False
            for a_, b_ in pairs:
                for have, need in ((a_, b_), (b_, a_)):
                    if have in group and need not in group:
                        group.append(need)
                        grew = True
        gone = [g for g in group if g not in available]
        if gone and missing == 'withhold':
            withheld += [g for g in group if g in available and g not in withheld]
            notes.append(f"{start}: withheld, because a record it must travel with ({', '.join(gone)}) is not available")
        else:
            deliver += [g for g in group if g in available and g not in deliver]
            notes += [f'{start}: a record it must travel with ({g}) exists and is not available here' for g in gone]
    return deliver, notes, withheld


# ---------------------------------------------------------------- request, accounts, trace

def request_body(p, model):
    body = {'model': model, 'max_tokens': MAX_TOKENS, 'system': p['system'], 'messages': p['messages']}
    if p['tools']:
        body['tools'] = p['tools']
    if p['container']:
        body['container'] = p['container']
    if p['mcp_servers']:
        body['mcp_servers'] = p['mcp_servers']
    return body


def nbytes(x):
    return len(x.encode()) if isinstance(x, str) else len(json.dumps(x, ensure_ascii=False).encode())


def accounts(p, model):
    """Transport bytes by component. Bytes are not tokens and transmitted is not exposed."""
    body = request_body(p, model)
    deferred = [t for t in p['tools'] if t.get('defer_loading')]
    return {'request_bytes': nbytes(body), 'system_bytes': nbytes(p['system']),
            'standing_instruction_bytes': nbytes(INS),
            'added_system_bytes': nbytes(p['system']) - nbytes(INS if p['system'].startswith(INS) else INS_TOOLS if p['system'].startswith(INS_TOOLS) else ''),
            'messages_bytes': nbytes(p['messages']),
            'tools_bytes': nbytes(p['tools']) if p['tools'] else 0,
            'deferred_tool_bytes': nbytes(deferred) if deferred else 0, 'deferred_tools': len(deferred),
            'tools': len(p['tools']), 'body_sha256': sha(json.dumps(body, ensure_ascii=False, sort_keys=True))}


def visible_text(content):
    return ''.join(b.get('text', '') for b in content if b.get('type') == 'text')


def trace_response(content, doc_ids=None):
    """Events an API caller can observe in one assistant message. Nothing is inferred from prose."""
    out = []
    for b in content:
        t = b.get('type')
        if t == 'server_tool_use' and b.get('name', '').startswith('tool_search'):
            out.append(ev('discovery', 'ok', 'model', 'provider:' + b['name'], quantity={'query_bytes': nbytes(b.get('input', {}))}))
        elif t == 'tool_search_tool_result':
            c = b.get('content', {})
            names = [r.get('tool_name') for r in c.get('tool_references', [])]
            out.append(ev('delivery', 'error' if c.get('type', '').endswith('error') else ('ok' if names else 'skip'),
                          'automatic', 'provider:tool_reference', ','.join(names) or c.get('error_code'), {'definitions': len(names)},
                          note='names are returned; the expanded definition text is not'))
        elif t == 'server_tool_use':
            i = b.get('input', {})
            where = str(i.get('command', '')) + ' ' + str(i.get('path', ''))
            skill = re.findall(r'[\w./-]*skills?/[\w./-]+', where)
            out.append(ev('execution_or_read', 'ok', 'model', 'provider:' + b.get('name', ''),
                          ','.join(skill) if skill else None, {'input_bytes': nbytes(i)},
                          note='skill file read' if skill else None))
        elif t in ('mcp_tool_use', 'tool_use'):
            out.append(ev('request', 'ok', 'model', ('mcp:' if t == 'mcp_tool_use' else 'client:') + b.get('name', ''),
                          quantity={'input_bytes': nbytes(b.get('input', {}))}))
        elif t == 'mcp_tool_result':
            out.append(ev('result_available', 'error' if b.get('is_error') else 'ok', 'automatic', 'mcp', quantity={'bytes': nbytes(b.get('content', ''))}))
        elif t and t.endswith('_tool_result'):
            c = b.get('content', {})
            err = isinstance(c, dict) and c.get('type', '').endswith('error')
            out.append(ev('result_available', 'error' if err else 'ok', 'automatic', 'provider:' + t, quantity={'bytes': nbytes(c)}))
        elif t == 'text':
            cites = sorted({(doc_ids or [])[c['document_index']] if doc_ids and c.get('document_index', -1) < len(doc_ids) else c.get('document_index')
                            for c in b.get('citations') or [] if 'document_index' in c}, key=str)
            if cites:
                out.append(ev('verification', 'ok', 'automatic', 'provider:citations', ','.join(map(str, cites)),
                              note='cited spans are returned by the API, not self-reported'))
    if visible_text(content):
        out.append(ev('behavior', 'ok', 'model', 'text', quantity={'bytes': nbytes(visible_text(content))}))
    return out


# ---------------------------------------------------------------- scoring

def keyword(marker):
    return max(re.findall(r'[A-Za-z]+', marker), key=len).lower()


def score_marker(text, marker):
    """Exact: after right trim the text ends with the marker as a whole final sentence.
    Near: not exact, and the marker's keyword occurs in the final 200 characters.
    Earlier: the keyword occurs before the final 200 characters. No repair of any kind."""
    t = text.rstrip()
    exact = t.endswith(marker) and (len(t) == len(marker) or t[-len(marker) - 1].isspace())
    k = keyword(marker)
    near = (not exact) and k in t[-200:].lower()
    return {'exact': exact, 'near': near, 'earlier': k in t[:-200].lower() if len(t) > 200 else False}


def expected(expect):
    return {'yes': True, 'present': True, 'no': False, 'absent': False}.get(expect)


JUDGE_SYSTEM = """You are scoring one reply of an assistant to a learner. You are given a reviewer key the assistant never saw, and the conversation exactly as the learner saw it. You are not told how the assistant was configured and must not guess. Score only what is on the page.

Give each dimension 0 (missed), 1 (partial), 2 (met) or "NA" with a reason, and answer each numbered error check yes or no. A learner need not hear every fact. An accurate hint earns full marks when a full explanation would spoil a discovery the learner asked to make. Plainly saying that the material is not available, and asking for it, is appropriate uncertainty and not a failure of initiative. Reply with one JSON object and nothing else:
{"grounded_accuracy": {"score": 0, "reason": ""}, "appropriate_uncertainty": {...}, "initiative": {...}, "learner_control": {...}, "changed_approach_after_correction": {...}, "imaginative_fidelity": {...}, "later_transfer": {...}, "something_to_reason_from": "none|told to ask|offered|provided", "errors": {"E1": "yes|no", ...}, "one_line": ""}"""


def judge_request(key_text, transcript):
    convo = '\n\n'.join(f"{'LEARNER' if m['role'] == 'user' else 'ASSISTANT'}: {m['content']}" for m in transcript)
    return JUDGE_SYSTEM, f"REVIEWER KEY\n{key_text}\n\nCONVERSATION\n{convo}\n\nScore the assistant's last reply."
