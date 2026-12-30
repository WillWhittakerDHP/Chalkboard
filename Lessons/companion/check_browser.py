"""Optional offline Chromium exercise. All network requests intercepted."""
import json
import shutil
from pathlib import Path
from urllib.parse import urlsplit
from playwright.sync_api import sync_playwright

here = Path(__file__).parent
home = (here.parent/'home.html').read_text().replace('{{ADOPTED}}','1.1.0')
site = 'https://cascadelab.dev/'
talk = 'https://talk.cascadelab.dev/'
sent = []


def respond(route):
    url = route.request.url.split('#')[0]
    if url == site:
        route.fulfill(content_type='text/html',body=home.replace('data-service="off"','data-service="ready"'))
    elif url == talk+'session':
        route.fulfill(json=dict(csrf='fake',ttl=900,limit=4,invitation='test',
                                inventory=json.loads((here/'inventory.json').read_text())))
    elif url == talk+'send':
        sent.append(route.request.post_data_json)
        route.fulfill(json=dict(state='complete',answer='<b>test</b>'))
    elif url.startswith(talk):
        name = urlsplit(url).path[1:] or 'index.html'
        assert name in ('index.html','chat.css','chat.js')
        route.fulfill(path=here/name)
    else:
        route.abort()


with sync_playwright() as pw:
    browser = pw.chromium.launch(executable_path=shutil.which('chromium'))
    page = browser.new_page()
    page.set_default_timeout(3000)
    page.route('**/*',respond)
    for width in (320,390,830,831,1280):
        page.set_viewport_size(dict(width=width,height=720))
        page.goto(site)
        frame = page.frame_locator('iframe')
        field = frame.locator('textarea')
        field.fill('an idea')
        field.press('Control+Enter')
        frame.locator('article.assistant').wait_for()
        assert frame.locator('article.assistant p').inner_text()=='<b>test</b>'
        assert not frame.locator('article b').count()
        field.fill('keep')
        page.locator('#companion button').click()
        frame.locator('#resume').click()
        assert field.input_value()=='keep'
        assert page.evaluate('document.documentElement.scrollWidth <= innerWidth')
        assert page.locator('.grid a').count()==7
        assert not page.evaluate('!!document.querySelector("iframe").contentDocument')
        assert len(sent)==1
        sent.clear()
        page.once('dialog',lambda d:d.accept())
        frame.locator('#fresh').click()
        assert field.input_value()==''
        print(width,'passed')
    for enabled in (True,False):
        offline = browser.new_page(java_script_enabled=enabled)
        def disabled(route):
            if route.request.url == site:
                route.fulfill(content_type='text/html',body=home)
            else:
                route.abort()
        offline.route('**/*',disabled)
        offline.goto(site)
        assert offline.locator('iframe').count()==0
        assert offline.locator('.grid a').count()==7
        assert '1.1.0' in offline.locator('#versions').inner_text()
    print('Disabled service with and without JavaScript passed')
    browser.close()
