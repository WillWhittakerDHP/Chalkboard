"""Run python3 -IB BoundCheck.py CascadeServer [--check].

Exercise lean_check retrieval across automatic corpus changes. Uses the real
request and receipt logic, synthetic jobs, fixed workspace and no live services.
The job may be queued, running or finished when the edition changes. The
original job must remain readable to its caller with its original arguments.
"""
import argparse
import ast
import asyncio
from contextvars import ContextVar
import json
from pathlib import Path
import sys
import tempfile
import time
from types import ModuleType, SimpleNamespace as NS


def isolated(path, names, env):
    nodes = [n for n in ast.parse(path.read_text()).body if getattr(n, 'name', '') in names]
    assert len(nodes) == len(names)
    exec(compile(ast.Module(body=nodes, type_ignores=[]), str(path), 'exec'), env)
    return NS(**{n.name: env[n.name] for n in nodes})


class Missing(Exception):
    pass


async def main(server, tmp):
    src = server / 'gateway/cascade_gateway'
    pkg = ModuleType('receipt_fixture')
    pkg.__path__ = [str(src)]
    C = pkg.core = NS(Ticket=object, GatewayError=Exception, NotFound=Missing,
        now=lambda: 'now', require=lambda *_: None, get_ws=lambda _: {},
        CALL=ContextVar('caller', default=None), CALL_PARTICIPANT=ContextVar('participant', default=None),
        incarnation=lambda _: use, ADMISSION=NS(position=lambda _: None))
    sys.modules[pkg.__name__] = pkg
    C.STATE = tmp
    C.ROOT = tmp
    pkg.research = NS(is_phase_c=lambda cid: cid=='Trial', canonical=lambda x:x,
                      _registry=lambda: {'Trial':'corpus:'+'d'*40})
    from receipt_fixture import checks, edition as ED, trials
    checks.LONG_POLL = 0.01
    ED.home = lambda: tmp
    (tmp/'editions').mkdir()
    stable = tmp/'editions'/'A'
    (tmp/'pinned.json').write_text(json.dumps({'d'*40:dict(state='ok', edition='A')}))
    def serve(edition):
        link = tmp/'current'
        link.unlink(missing_ok=True)
        if edition:
            link.symlink_to(tmp/'editions'/edition)
    
    for d in (stable, tmp/'editions'/'B'):
        (d/'reader').mkdir(parents=True)
        (d/'reader/TOOL').touch()
        (d/'EDITION.json').write_text(json.dumps(dict(schema=ED.SCHEMA,revision=d.name.lower()*40)))
    PU = isolated(src/'pointofuse.py', ['edition'], dict(ED=ED))
    PU.BARRED = dict(not_looked_up=True)
    PU.after_check = lambda *_: None
    async def read():
        return checks.Source('fixed')
    checks.reader = lambda *_: read
    C.parse_json_tail = lambda _: dict(ok=True)
    C.stamp_currency = lambda _, value: value
    C.ADMISSION.ticket = lambda *_: NS(id='fixture', started_at=None, queued_at=time.time(), state='queued')
    async def execute(ws, profile, args, ticket):
        await admitted.wait()
        ticket.state = 'running'
        ticket.started_at = time.time()
        await ticket.begin()
        await finished.wait()
        return dict(args=args), '', ''
    C.run_job = execute
    ops = isolated(src/'app.py', ['op_lean_check', 'followed'], dict(
        ED=ED, C=C, PU=PU, R=NS(is_commission_number=lambda _: False), checks=checks,
        me=lambda: NS(connection='reader'), asyncio=asyncio, json=json, re=__import__('re'),
        glossed_theorems=lambda *_: {}))
    async def query(cid=None, path='A.lean', **kw):
        args={'commission': 'Trial' if ED.PIN.get() else 'CE-592'}
        prev = ED.PIN.get()
        try:
            await trials.gate('lean_check',args)
            assert ED.SNAP.get()
            return await ops.op_lean_check('fixture', [path], check_id=cid, **kw)
        finally:
            ED.SNAP.set(None)
            ED.PIN.set(prev)
    bad = []
    for stage in ('queued', 'running', 'complete'):
        for a, b, barred in [('A','A',False), ('A','B',True), ('A','B',False),
                             ('A',None,False), (None,'B',False)]:
            use = 'one'
            serve(a)
            checks.RUNS = checks.CheckRuns()
            admitted, finished = asyncio.Event(), asyncio.Event()
            if stage != 'queued':
                admitted.set()
            if stage == 'complete':
                finished.set()
            opts = dict(must_not_use=['Other']) if barred else {}
            first = await query(**opts)
            assert first['state'] == stage
            cid = first['check_id']
            serve(b)
            admitted.set()
            finished.set()
            await checks.RUNS.runs[cid].task
            try:
                again = await query(cid, **opts)
            except Missing as e:
                assert 'other inputs' in str(e)
                bad.append((stage, a, b, barred))
                serve(a)
                recovered = await query(cid, **opts)
                assert recovered['state']=='complete' and recovered['check_id']==cid and not recovered['new_submission']
                serve(b)
            else:
                assert again['state'] == 'complete' and not again['new_submission']
                args = again['job']['args']
                assert (args[args.index('--corpus')+1] if '--corpus' in args else None) == (None if barred else a)
            for change in [dict(connected=True), dict(path='B.lean'), dict(must_not_import=['New']),
                           dict(must_not_use=['New']), dict(pin=True), dict(incarnation=True)]:
                use = 'two' if change.pop('incarnation', False) else 'one'
                token = ED.PIN.set('other' if change.pop('pin', False) else None)
                try:
                    await query(cid, **(opts | change))
                except Missing:
                    pass
                else:
                    raise AssertionError('changed input accepted')
                finally:
                    ED.PIN.reset(token)
            use = 'one'
            fresh = await query(**opts)
            assert fresh['new_submission'] and fresh['check_id'] != cid
            args = fresh['job']['args']
            assert (args[args.index('--corpus')+1] if '--corpus' in args else None) == (None if barred else b)
    print('15 retrievals, rejected', len(bad), bad)
    print('recovered after moving back', len(bad))
    print('90 changed inputs refused, 15 fresh checks selected current input')
    return bad


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('server', type=Path)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        parser.error('enable assertions')
    with tempfile.TemporaryDirectory() as tmp:
        failures = asyncio.run(main(args.server.resolve(), Path(tmp)))
    if args.check and failures:
        raise SystemExit(1)
