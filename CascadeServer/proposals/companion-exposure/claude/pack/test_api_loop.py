#!/usr/bin/env python3
"""The api track's loop and budget against a local stub. It checks this code, not Claude: the stub returns the documented
response shapes, so nothing here is evidence about the provider. Run: python3 test_api_loop.py"""
import http.server
import json
import os
import sys
import tempfile
import threading
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
import exposure as X
import run as R

SCRIPT, SEEN = [], []


class Stub(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        SEEN.append((dict(self.headers), json.loads(self.rfile.read(int(self.headers['content-length'])))))
        status, reply = SCRIPT.pop(0)
        data = json.dumps(reply).encode()
        self.send_response(status)
        self.send_header('content-length', str(len(data)))
        self.end_headers()
        self.wfile.write(data)

    def log_message(self, *a):
        pass


def msg(content, stop, **kw):
    return 200, dict(content=content, stop_reason=stop, model='claude-haiku-5-5', usage=dict(input_tokens=1000, output_tokens=100), **kw)


text = lambda t: {'type': 'text', 'text': t}
U = [{'role': 'user', 'content': X.FX['exp2']['opening']}]


class Loop(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = http.server.ThreadingHTTPServer(('127.0.0.1', 0), Stub)
        threading.Thread(target=cls.server.serve_forever, daemon=True).start()
        R.API_BASE = f'http://127.0.0.1:{cls.server.server_port}'

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()

    def setUp(self):
        SCRIPT.clear()
        SEEN.clear()
        self.dir = tempfile.TemporaryDirectory()
        R.BUDGET.path = Path(self.dir.name) / 'spend'
        os.environ.update(ANTHROPIC_API_KEY='stub-not-a-key', CE598_CAP_USD='10')

    def tearDown(self):
        self.dir.cleanup()

    def used(self):
        return sum(R.BUDGET.read().values())

    def test_client_read_runs_and_returns(self):
        SCRIPT.extend([msg([{'type': 'tool_use', 'id': 't1', 'name': 'records_read', 'input': {'id': 'mc-05-construction'}}], 'tool_use'),
                       msg([text('done')], 'end_turn')])
        out = R.api_turn(X.exp2_plan('F', {}, U), 'claude-haiku-5-5')
        self.assertEqual(out['text'], 'done')
        sent = SEEN[1][1]['messages']
        self.assertEqual([m['role'] for m in sent], ['user', 'assistant', 'user'])
        self.assertIn('[mc-06-withdrawal]', sent[2]['content'][0]['content'])     # the correction travelled
        self.assertEqual(sent[2]['content'][0]['tool_use_id'], 't1')

    def test_paused_turn_continues_unchanged_with_its_container(self):
        paused = [{'type': 'server_tool_use', 'id': 's1', 'name': 'bash_code_execution', 'input': {'command': 'cat /skills/reply-conventions/SKILL.md'}}]
        SCRIPT.extend([msg(paused, 'pause_turn', container={'id': 'c1'}), msg([text('done')], 'end_turn')])
        p = X.exp1_plan('C', {}, 'lex', [{'role': 'user', 'content': 'x'}], X.FX['markers'][0], state={'skills': {'exp1:real:0': {'skill_id': 'k', 'version': 'v'}}})
        out = R.api_turn(p, 'claude-haiku-5-5')
        self.assertEqual(SEEN[1][1]['messages'][-1], {'role': 'assistant', 'content': paused})
        self.assertEqual(SEEN[1][1]['container']['id'], 'c1')
        self.assertTrue(SEEN[1][1]['container']['skills'])
        self.assertTrue(any(e.get('note') == 'skill file read' for e in out['events']))

    def test_settles_to_reported_usage(self):
        SCRIPT.append(msg([text('ok')], 'end_turn'))
        R.api_turn(X.exp2_plan('A', {}, U), 'claude-haiku-5-5')
        self.assertAlmostEqual(self.used(), (1000 * 0.10 + 100 * 0.50) / 1e6)

    def test_cap_stops_before_sending(self):
        os.environ['CE598_CAP_USD'] = '0.0001'
        with self.assertRaises(RuntimeError):
            R.api_turn(X.exp2_plan('A', {}, U), 'claude-haiku-5-5')
        self.assertEqual(SEEN, [])

    def test_no_cap_and_unpriced_model_are_refused(self):
        with self.assertRaises(SystemExit):
            R.api_turn(X.exp2_plan('A', {}, U), 'claude-unknown')
        del os.environ['CE598_CAP_USD']
        with self.assertRaises(SystemExit):
            R.api_turn(X.exp2_plan('A', {}, U), 'claude-haiku-5-5')
        self.assertEqual(SEEN, [])

    def test_unknown_outcome_keeps_the_reservation(self):
        SCRIPT.append((500, {'error': {'type': 'api_error'}}))
        p = X.exp2_plan('A', {}, U)
        out = R.api_turn(p, 'claude-haiku-5-5')
        self.assertEqual(out['calls'][0]['status'], 500)
        self.assertAlmostEqual(self.used(), R.BUDGET.worst(X.request_body(p, 'claude-haiku-5-5')))

    def test_every_loop_is_bounded(self):
        SCRIPT.extend([msg([text('.')], 'pause_turn')] * 20)
        R.api_turn(X.exp2_plan('A', {}, U), 'claude-haiku-5-5')
        self.assertEqual(len(SEEN), 8)


if __name__ == '__main__':
    unittest.main()
