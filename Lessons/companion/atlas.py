"""Exact public pointing only. No search text travels to the Atlas."""
import asyncio
import json
import re
from urllib.parse import quote

from aiohttp import ClientSession, ClientTimeout

ROOT = 'https://cascadelab.dev/atlas/lean/'


async def resolve(read, kind, name):
    if kind not in ('card','d') or not isinstance(name,str) or not 0 < len(name) <= 300:
        raise ValueError()
    rev = (await read('api/editions'))['head']
    if not re.fullmatch('[0-9a-f]{40}',rev):
        raise ValueError()
    prefix = 'graph/'+rev+'/'
    manifest = await read(prefix+'manifest.json')
    view = manifest['view']
    if (manifest['revision'] != rev or not manifest['current'] or not manifest['complete']
            or manifest['population']['masked'] or not manifest['foundation_build']
            or manifest['foundation_build'] not in manifest['edition']
            or not re.fullmatch('[0-9a-f]{16}',view)):
        raise ValueError()
    field = 'modules' if kind == 'card' else 'names'
    index = await read(prefix+field+'.json?view='+view)
    if index['view'] != view:
        raise ValueError()
    names = index[field] if kind == 'd' else [m['name'] for m in index[field]]
    if names.count(name) != 1:
        raise ValueError()
    if manifest != await read(prefix+'manifest.json') or rev != (await read('api/editions'))['head']:
        raise ValueError()
    return dict(url=ROOT+'e/'+rev+'/#'+kind+'='+quote(name,safe=''),
                edition=manifest['edition'],view=view)


async def lookup(kind, name):
    async with ClientSession(timeout=ClientTimeout(total=6)) as session:
        async def read(path):
            async with session.get(ROOT+path,allow_redirects=False) as response:
                if response.status != 200:
                    raise ValueError()
                data = bytearray()
                async for chunk in response.content.iter_chunked(65536):
                    data.extend(chunk)
                    if len(data)>4194304:
                        raise ValueError()
                return json.loads(data)
        return await asyncio.wait_for(resolve(read,kind,name),15)
