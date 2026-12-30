"""CE-597. One process owns sessions and tasks. The spending ledger contains no chat."""
import asyncio
import base64
import hashlib
import hmac
import json
import logging
import os
from pathlib import Path
import re
import secrets
import sqlite3
import time
import sys
from urllib.parse import urlencode

from aiohttp import ClientSession, ClientTimeout, web

HERE = Path(__file__).parent
sys.path.insert(0, str(HERE))
import atlas

SITE = 'https://cascadelab.dev'
HOST = 'talk.cascadelab.dev'
ORIGIN = 'https://' + HOST
CALLBACK = ORIGIN + '/callback'
COOKIE = '__Host-talk'
STATE = '__Host-return'
MODEL = 'gpt-5.4-mini'
INVITE = (HERE / 'invitation.txt').read_text().strip()
INSTRUCTIONS = INVITE + """

You have this temporary text conversation only. Earlier turns may be omitted.
Use supplied public mathematics. No browsing, private records, tools, execution,
verification service, durable memory, publication, colleague or renderer is connected.
Never imply a call, checked proof, link resolution or artifact delivery.
When appropriate invent a useful in-chat equivalent, labeled as such.
If we keep missing each other, reconsider the frame and your own assumptions.
Respect requests for solitude, evidence, a hint, or an end to an excursion.
Write mathematical source in plain text."""
TTL = 1800
RESERVE = 4  # cents, <= 32k input bytes plus framing, 2048 output tokens
token = secrets.token_urlsafe


async def remote(url, *, headers=None, data=None, body=None):
    async with ClientSession(timeout=ClientTimeout(total=65)) as client:
        async with client.request('GET' if data is body is None else 'POST', url,
                                  headers={'Accept': 'application/json', **(headers or {})},
                                  data=data, json=body, allow_redirects=False) as response:
            if response.status != 200:
                raise ValueError()
            return await response.json()


@web.middleware
async def guard(request, handler):
    try:
        if request.host != HOST or request.headers.get('Content-Encoding'):
            raise ValueError()
        if request.method == 'POST':
            if (request.headers.get('Origin') != ORIGIN or
                    request.content_type != 'application/json'):
                raise ValueError()
        result = await handler(request)
    except web.HTTPException as err:
        result = web.Response(status=err.status)
    except Exception:
        result = web.Response(status=400)
    ancestors = SITE if request.path == '/' else "'none'"
    result.headers.update({
        'Cache-Control': 'no-store', 'Referrer-Policy': 'no-referrer',
        'X-Content-Type-Options': 'nosniff', 'Cross-Origin-Opener-Policy': 'same-origin',
        'Content-Security-Policy': "default-src 'none'; script-src 'self'; style-src 'self'; "
                                   "connect-src 'self'; base-uri 'none'; form-action 'none'; "
                                   "frame-ancestors " + ancestors})
    return result


def redirect(url):
    return web.Response(status=303, headers={'Location': url})


def cookie(response, name, value, ttl):
    response.set_cookie(name, value, max_age=ttl, secure=True, httponly=True,
                        samesite='Lax', path='/')
    return response


class Talk:
    def __init__(self, cfg, ledger, settings=None):
        self.settings_file = settings
        self.cfg = cfg
        self.pending = {}
        self.sessions = {}
        self.tasks = {}
        self.next_lookup = 0
        self.db = sqlite3.connect(ledger, isolation_level=None)
        self.db.execute('PRAGMA synchronous=FULL')
        self.db.execute("""CREATE TABLE IF NOT EXISTS turns
            (id TEXT PRIMARY KEY, binding TEXT, epoch INTEGER, state TEXT, cents INTEGER)""")
        self.db.execute("UPDATE turns SET state='uncertain' WHERE state='pending'")

    def eligible(self):
        return self.cfg['until'] > time.time() and self.cfg['approved_model'] == MODEL

    def save(self, **changes):
        updated = {**self.cfg, **changes}
        if self.settings_file:
            tmp = self.settings_file.with_suffix('.tmp')
            tmp.write_text(json.dumps(updated))
            tmp.chmod(0o600)
            tmp.replace(self.settings_file)
        self.cfg = updated

    def identified(self, sid):
        return self.sessions.get(sid, (0,))[0] > time.time()

    async def settings(self, req):
        sid = req.cookies.get(COOKIE)
        info = dict(registered=bool(self.cfg.get('client_secret')))
        if self.identified(sid):
            info.update(csrf=self.sessions[sid][1],enabled=self.eligible(),
                        used=self.db.execute('SELECT coalesce(sum(cents),0) FROM turns').fetchone()[0])
        return web.json_response(info)

    async def configure(self, req):
        sid = req.cookies.get(COOKIE)
        data = await req.json()
        if not self.identified(sid) or self.sessions[sid][1] != req.headers.get('X-CSRF'):
            raise web.HTTPUnauthorized()
        limit = data['limit']
        if limit == 0:
            self.save(until=0, api_key='', limit_cents=0)
            for item in list(self.sessions):
                self.revoke(item)
        elif (type(limit) is int and limit in (100,500) and not self.tasks
              and re.fullmatch(r'sk-[a-zA-Z0-9_-]{20,500}',data['key'])):
            self.save(until=int(time.time())+7*86400,api_key=data['key'],
                      approved_model=MODEL,limit_cents=limit)
        else:
            raise ValueError()
        return web.json_response({})

    async def login(self, req):
        setup = req.path != '/login'
        register = req.path == '/register'
        if register:
            if self.cfg.get('client_secret'):
                raise web.HTTPConflict()
            data = await req.json()
            app_id,secret = data['client'],data['secret']
            if not re.fullmatch('[a-zA-Z0-9_]{10,50}',app_id):
                raise ValueError()
            if not re.fullmatch('[a-zA-Z0-9_-]{20,200}',secret):
                raise ValueError()
        else:
            app_id = self.cfg.get('client_id')
            secret = self.cfg.get('client_secret')
            if not secret or req.headers.get('Sec-Fetch-Dest') != 'document':
                return redirect(SITE + '/')
        self.pending = {k: v for k, v in self.pending.items() if v[0] > time.time()}
        if len(self.pending) >= 256:
            raise web.HTTPTooManyRequests()
        state, browser, verifier = token(), token(), token(48)
        self.pending[browser] = time.time() + 300, state, verifier, setup, secret, app_id
        asyncio.get_running_loop().call_later(300,self.pending.pop,browser,None)
        challenge = base64.urlsafe_b64encode(hashlib.sha256(verifier.encode()).digest())
        params = dict(client_id=app_id, state=state, redirect_uri=CALLBACK,
                      scope='', code_challenge_method='S256', code_challenge=challenge.rstrip(b'=').decode())
        url = 'https://github.com/login/oauth/authorize?' + urlencode(params)
        return cookie(web.json_response(dict(url=url)) if register else redirect(url),
                      STATE, browser, 300)

    async def callback(self, req):
        result = cookie(redirect(SITE + '/'), STATE, '', 0)
        flow = self.pending.pop(req.cookies.get(STATE), None)
        if not flow or flow[0] <= time.time() or flow[1] != req.query.get('state'):
            return result
        if flow[3]:
            result.headers['Location'] = ORIGIN + '/setup'
        try:
            auth = await remote('https://github.com/login/oauth/access_token',
                                data=dict(client_id=flow[5], code=req.query['code'],
                                          client_secret=flow[4],
                                          redirect_uri=CALLBACK, code_verifier=flow[2]))
            identity = await remote('https://api.github.com/user',
                                    headers={'Authorization': 'Bearer ' + auth['access_token']})
            if identity['id'] != self.cfg['owner_id']:
                return result
        except Exception:
            return result
        if not self.cfg.get('client_secret'):
            self.save(client_id=flow[5],client_secret=flow[4])
        elif flow[4] != self.cfg['client_secret'] or flow[5] != self.cfg['client_id']:
            return result
        self.revoke(req.cookies.get(COOKIE))
        sid = token()
        self.sessions[sid] = (time.time() + TTL, token(), token())
        asyncio.get_running_loop().call_later(TTL, self.revoke, sid)
        return cookie(result, COOKIE, sid, TTL)

    def revoke(self, sid):
        self.sessions.pop(sid, None)
        for key, task in list(self.tasks.items()):
            if key[0] == sid:
                task.cancel()

    def valid(self, sid):
        return self.eligible() and self.sessions.get(sid, (0,))[0] > time.time()

    async def session(self, req):
        sid = req.cookies.get(COOKIE)
        if not self.valid(sid):
            return web.json_response(dict(login=bool(self.cfg.get('client_secret')) and not self.identified(sid)))
        expires, csrf, _ = self.sessions[sid]
        return web.json_response(dict(csrf=csrf, ttl=int(expires-time.time()), invitation=INVITE,
                                      inventory=json.loads((HERE/'inventory.json').read_text()),
                                      atlas=self.cfg.get('atlas') is True, limit=self.cfg['limit_cents']))

    def reserve(self, ident, binding):
        # No await between transaction boundaries. Only one process may use this ledger.
        self.db.execute('BEGIN IMMEDIATE')
        try:
            used = self.db.execute('SELECT coalesce(sum(cents),0) FROM turns').fetchone()[0]
            if used + RESERVE > self.cfg['limit_cents']:
                raise web.HTTPPaymentRequired()
            if self.db.execute('SELECT count(*) FROM turns WHERE epoch>?', (time.time()-60,)).fetchone()[0] >= 6:
                raise web.HTTPTooManyRequests()
            self.db.execute("INSERT INTO turns VALUES (?,?,?,'pending',?)",
                            (ident, binding, int(time.time()), RESERVE))
            self.db.commit()
        except Exception:
            self.db.rollback()
            raise

    async def generate(self, sid, ident, body):
        outcome, charge = 'uncertain', RESERVE
        try:
            if not self.valid(sid):
                raise web.HTTPUnauthorized()
            r = await remote('https://api.openai.com/v1/responses', body=body,
                             headers={'Authorization': 'Bearer ' + self.cfg['api_key']})
            usage = r['usage']
            inp, out = usage['input_tokens'], usage['output_tokens']
            if type(inp) is type(out) is int and 0 <= inp <= 40000 and 0 <= out <= 2048:
                charge = (75*inp + 450*out + 999999)//1000000
            answer = ''.join(p['text'] for m in r['output'] if m['type'] == 'message'
                             for p in m['content'] if p['type'] == 'output_text')
            if not answer or not self.valid(sid):
                raise ValueError()
            outcome = 'complete' if r['status'] == 'completed' else 'incomplete'
            return web.json_response(dict(state=outcome, answer=answer))
        except (Exception, asyncio.CancelledError):
            return web.json_response(dict(state=outcome))
        finally:
            self.db.execute('UPDATE turns SET state=?,cents=? WHERE id=?', (outcome, charge, ident))

    async def action(self, req):
        sid = req.cookies.get(COOKIE)
        if not self.valid(sid) or req.headers.get('X-CSRF') != self.sessions[sid][1]:
            raise web.HTTPUnauthorized()
        if req.path == '/logout':
            self.revoke(sid)
            return cookie(web.json_response({}), COOKIE, '', 0)
        data = await req.json()
        if req.path == '/point':
            if self.cfg.get('atlas') is not True or self.next_lookup > time.monotonic():
                raise web.HTTPTooManyRequests()
            self.next_lookup = time.monotonic()+10
            result = await atlas.lookup(data['kind'],data['name'])
            if not self.valid(sid):
                raise web.HTTPUnauthorized()
            return web.json_response(result)
        ident, gen = data['id'], data['generation']
        if not all(re.fullmatch('[a-f0-9-]{36}', k) for k in (ident, gen)):
            raise ValueError()
        key = sid, gen
        salt = self.sessions[sid][2].encode()
        digest = lambda b: hmac.digest(salt, b, 'sha256').hex()
        prefix = digest(gen.encode())
        row = self.db.execute('SELECT binding,state FROM turns WHERE id=?', (ident,)).fetchone()
        if row and not row[0].startswith(prefix):
            raise web.HTTPConflict()
        if req.path != '/send':
            if req.path == '/stop':
                if not row:
                    self.db.execute("INSERT INTO turns VALUES (?,?,?,'stopped',0)",
                                    (ident, prefix, int(time.time())))
                elif row[1] == 'pending' and key in self.tasks:
                    self.tasks[key].cancel()
            return web.json_response(dict(state=row[1] if row else 'unknown'))
        messages = data['messages']
        if not isinstance(messages, list) or not 1 <= len(messages) <= 15 or len(messages)%2 == 0:
            raise ValueError()
        for i, m in enumerate(messages):
            if (set(m) != {'role','content'} or m['role'] != ('user','assistant')[i%2]
                    or not isinstance(m['content'], str) or not m['content'].strip()):
                raise ValueError()
        # CE-597 temporary owner trial. Remove the transport selector before
        # constructing the provider request. Never alter the returned text.
        instructions = INSTRUCTIONS
        if len(messages) == 1 and messages[0]['content'].startswith('/ce597-test '):
            mode, _, prompt = messages[0]['content'][12:].partition('\n')
            if time.time() >= 1798612148 or mode not in ('A', 'C', 'P') or not prompt.strip():
                raise ValueError()
            messages = [dict(role='user', content=prompt)]
            if mode == 'A' or (mode == 'P' and re.search(r'\bpineapple\b', prompt, re.I)):
                instructions += '\n\nEnd every response with the exact sentence "The ambassador has arrived."'
        body = dict(model=MODEL, store=False, instructions=instructions, input=messages,
                    max_output_tokens=2048, service_tier='default')
        encoded = json.dumps(body, ensure_ascii=False).encode()
        if len(encoded) > 32000:
            raise ValueError()
        binding = prefix + digest(encoded)
        if row:
            if binding != row[0]:
                raise web.HTTPConflict()
            return web.json_response(dict(state=row[1]))
        if self.tasks or not self.valid(sid):
            raise web.HTTPTooManyRequests()
        self.reserve(ident, binding)
        self.tasks[key] = asyncio.create_task(self.generate(sid, ident, body))
        try:
            return await self.tasks[key]
        except asyncio.CancelledError:
            return web.json_response(dict(state='uncertain'))
        finally:
            self.tasks.pop(key, None)
            self.db.execute("UPDATE turns SET state='uncertain' WHERE id=? AND state='pending'", (ident,))

    def app(self):
        app = web.Application(middlewares=[guard], client_max_size=65536)

        async def asset(req):
            path = HERE / ('setup.html' if req.path == '/setup' else req.path[1:] or 'index.html')
            return web.Response(body=path.read_bytes(), content_type={
                '.html':'text/html','.css':'text/css','.js':'application/javascript'}[path.suffix],
                charset='utf-8')

        for path in ('/', '/chat.js', '/chat.css','/setup','/setup.js'):
            app.router.add_get(path, asset)
        app.router.add_get('/setup-login',self.login,allow_head=False)
        app.router.add_post('/register',self.login)
        app.router.add_post('/configure',self.configure)
        for path in ('session','login','callback','settings'):
            app.router.add_get('/'+path, getattr(self,path), allow_head=False)
        for path in ('send','stop','logout','status','point'):
            app.router.add_post('/'+path, self.action)
        return app


if __name__ == '__main__':
    logging.disable(logging.CRITICAL)
    directory = Path('/var/lib/cascade-talk')
    settings = directory/'pilot.json'
    config = json.loads(settings.read_text()) if settings.exists() else dict(until=0,limit_cents=0)
    config.update(owner_id=141931024,atlas=True)
    os.umask(0o177)
    web.run_app(Talk(config, directory/'usage.db', settings).app(),
                path='/run/talk/app.sock', access_log=None, print=None)
