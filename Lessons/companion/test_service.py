"""Run with python -m unittest from this directory. No live credentials."""
import asyncio
import json
import time
import unittest
from unittest.mock import patch, AsyncMock
import uuid
from urllib.parse import urlsplit, parse_qs

from aiohttp.test_utils import TestClient, TestServer
import service as s


class OwnerTest(unittest.IsolatedAsyncioTestCase):
    async def asyncSetUp(self):
        self.talk = s.Talk(dict(owner_id=12, client_id='demo', client_secret='demo',
                                approved_model=s.MODEL, until=time.time()+3600,
                                limit_cents=4, api_key='demo'), ':memory:')
        self.client = TestClient(TestServer(self.talk.app()))
        await self.client.start_server()
        self.host = {'Host':s.HOST}
        self.h = {**self.host, 'Origin':s.ORIGIN, 'X-CSRF':'proof', 'Cookie':s.COOKIE+'=s'}
        self.talk.sessions['s'] = time.time()+300, 'proof', 'salt'
        self.payload = dict(id=str(uuid.uuid4()), generation=str(uuid.uuid4()),
                            messages=[dict(role='user',content='hello')])

    async def asyncTearDown(self):
        await self.client.close()
        self.talk.db.close()

    async def test_identity_and_replay(self):
        for user in (13,12):
            r = await self.client.get('/login', headers={**self.host,'Sec-Fetch-Dest':'document'},
                                      allow_redirects=False)
            state = parse_qs(urlsplit(r.headers['Location']).query)['state'][0]
            route = '/callback?code=test&state='+state
            h = {**self.host, 'Cookie':s.STATE+'='+r.cookies[s.STATE].value}
            with patch.object(s, 'remote', AsyncMock(side_effect=[{'access_token':'x'}, {'id':user}])):
                result = await self.client.get(route, headers=h, allow_redirects=False)
                self.assertEqual(s.COOKIE in result.cookies,user==12)
                replay = await self.client.get(route,headers=h,allow_redirects=False)
                self.assertNotIn(s.COOKIE,replay.cookies)

    async def send(self, **kw):
        return await self.client.post('/send', headers=self.h, json={**self.payload,**kw})

    async def test_isolation(self):
        for k in ('Origin','Host','X-CSRF','Cookie'):
            r = await self.client.post('/send',headers={**self.h,k:'invalid'},json=self.payload)
            self.assertIn(r.status,(400,401))
        self.assertEqual((await self.send(messages=[dict(role='system',content='hi')])).status,400)
        self.talk.cfg['until']=0
        self.assertEqual((await self.send()).status,401)

    async def test_lost_send(self):
        with patch.object(s,'remote',AsyncMock(side_effect=TimeoutError)) as provider:
            for _ in range(2):
                self.assertEqual((await (await self.send()).json())['state'],'uncertain')
            self.assertEqual((await self.send(messages=[dict(role='user',content='changed')])).status,409)
            self.assertEqual((await self.send(id=str(uuid.uuid4()))).status,402)
            self.assertEqual(provider.await_count,1)
            self.assertNotIn('hello',str(list(self.talk.db.iterdump())))

    async def test_answer(self):
        result = dict(status='completed',usage=dict(input_tokens=100,output_tokens=10),
                      output=[dict(type='message',content=[dict(type='output_text',text='test')])])
        with patch.object(s,'remote',AsyncMock(return_value=result)) as provider:
            self.assertEqual((await (await self.send()).json())['answer'],'test')
            self.assertNotIn('answer',await (await self.send()).json())
            self.assertFalse(provider.await_args.kwargs['body']['store'])
            self.assertEqual(provider.await_count,1)

    async def test_stop(self):
        event = asyncio.Event()

        async def slow(*args,**kwargs):
            event.set()
            await asyncio.sleep(30)

        with patch.object(s,'remote',slow):
            pending = asyncio.create_task(self.send())
            await asyncio.wait_for(event.wait(),2)
            self.assertEqual((await self.send(id=str(uuid.uuid4()))).status,429)
            await self.client.post('/stop',headers=self.h,json=self.payload)
            self.assertEqual((await (await pending).json())['state'],'uncertain')
            self.assertEqual((await self.send(id=str(uuid.uuid4()))).status,402)

    def test_inventory(self):
        expected = {str(i)+m for i in range(1,10) for m in 'ABSM'} | {'K'+str(i) for i in range(1,11)}
        self.assertEqual(set(json.loads((s.HERE/'inventory.json').read_text())),expected)


class AtlasTest(unittest.IsolatedAsyncioTestCase):
    async def test_exact_and_stale(self):
        rev = 'a'*40
        view = 'b'*16
        head = dict(head=rev)
        manifest = dict(view=view, revision=rev, edition='corpus--test', foundation_build='test',
                        current=True, complete=True, population=dict(masked=False))
        data = dict(view=view, names=['A.B'])
        result = await s.atlas.resolve(AsyncMock(side_effect=[head,manifest,data,manifest,head]),'d','A.B')
        self.assertTrue(result['url'].endswith('/#d=A.B'))
        for failed in ([head,manifest,data,manifest,dict(head='c'*40)],
                       [head,manifest,dict(view='stale')], [head,manifest,ValueError()],
                       [head,dict(manifest,current=False)], [head,manifest,dict(view=view,names=[])]):
            with self.assertRaises(ValueError):
                await s.atlas.resolve(AsyncMock(side_effect=failed),'d','A.B')


class SetupTest(unittest.IsolatedAsyncioTestCase):
    async def test_registration(self):
        talk = s.Talk(dict(owner_id=12,client_id='pinned',until=0),':memory:')
        async with TestClient(TestServer(talk.app())) as client:
            h = {'Host':s.HOST,'Origin':s.ORIGIN}
            for owner in (33,12):
                r = await client.post('/register',headers=h,json={'client':'pinned123456','secret':'x'*40})
                state = parse_qs(urlsplit((await r.json())['url']).query)['state'][0]
                self.assertNotIn('client_secret',talk.cfg)
                with patch.object(s,'remote',AsyncMock(side_effect=[{'access_token':'test'},{'id':owner}])):
                    r = await client.get('/callback?code=sample&state='+state,allow_redirects=False,
                                         headers={**h,'Cookie':s.STATE+'='+r.cookies[s.STATE].value})
                self.assertEqual('client_secret' in talk.cfg,owner==12)
            self.assertFalse(talk.eligible())
            self.assertEqual(talk.cfg['client_id'],'pinned123456')
            self.assertEqual((await client.post('/register',headers=h,json={})).status,409)
            self.assertEqual((await client.post('/configure',headers=h,json={'limit':0})).status,401)
            h['Cookie'] = s.COOKIE+'='+r.cookies[s.COOKIE].value
            info = await (await client.get('/settings',headers=h)).json()
            h['X-CSRF'] = info['csrf']
            self.assertEqual((await client.post('/configure',headers=h,json={'limit':100,'key':'sk-'+'x'*40})).status,200)
            self.assertTrue(talk.eligible())
            self.assertNotIn('sk-',await (await client.get('/settings',headers=h)).text())
            self.assertEqual((await client.post('/configure',headers=h,json={'limit':0})).status,200)
            self.assertFalse(talk.eligible())
            self.assertFalse(talk.cfg['api_key'])
        talk.db.close()
