"""Build and exercise both entry points in isolated mobile browsers. No external network."""
from datetime import datetime, timedelta, timezone
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from playwright.sync_api import sync_playwright

LESSONS = Path(__file__).resolve().parents[1]
SITE = 'https://cascadelab.dev'
NOW = datetime.now(timezone.utc).replace(microsecond=0)


def stamp(days):
    return (NOW + timedelta(days=days)).isoformat()


def exercise(browser, site, width):
    data = dict(editing=True, sources=[dict(id='registry', through=stamp(0), start=stamp(-50)),
                                     dict(id='github', gap='Unavailable', through=stamp(-10))],
                items=[dict(id='g', title='Research tools', group=True),
                       dict(id='a', parent='g', source='registry', stage='review', title='Review index',
                            assignment='Reviewer', commission='CE-1', owner=True, updated=stamp(-8),
                            issue='https://github.com/example/project/issues/1',
                            next='Choose which proposal to test.', checkpoint='Both proposals passed review.'),
                       dict(id='b', parent='g', source='registry', stage='blocked', title='Build index',
                            links=[dict(kind='thread', provider='Claude', url='https://claude.ai/chat/example'),
                                   dict(kind='thread', url='https://claude.ai.fake.com/chat/fake'),
                                   dict(kind='thread', url='https://chatgpt.com/share/123')])],
                events=[dict(id='change', source='registry', item='a', at=stamp(-12), seen=stamp(-1),
                             summary='Reviewers tested two proposals and both passed.')])
    errors, requests, navigations = [], [], []
    def route(r):
        u = r.request.url
        if u == 'https://claude.ai/chat/example':
            assert r.request.is_navigation_request() and r.request.method == 'GET'
            assert 'referer' not in r.request.headers
            navigations.append(u)
            r.fulfill(content_type='text/html',body='Synthetic original thread')
            return
        requests.append(u)
        assert u.startswith(SITE + '/') and r.request.method == 'GET', u
        path = u[len(SITE)+1:]
        if path == 'work/feed.json':
            r.fulfill(json=data)
        elif path == '_lesson/versions':
            r.fulfill(json={})
        else:
            r.fulfill(path=site / (path + 'index.html' if not path or path.endswith('/') else path))

    ctx = browser.new_context(viewport=dict(width=width,height=740),is_mobile=True,has_touch=True)
    ctx.route('**/*',route)
    page = ctx.new_page()
    page.set_default_timeout(2500)
    page.on('pageerror',lambda e: errors.append(str(e)))
    page.goto(SITE+'/')
    tile = page.get_by_role('link', name='Work', exact=True)
    assert tile.is_visible() and tile.get_attribute('href')=='/work/'
    assert not tile.get_attribute('target')
    assert page.locator('#work-entry .banner svg').is_visible()
    page.get_by_text('Catch up without chat').click()
    ui = page.locator('#catchup')
    q = page.locator('#will-questions')
    def tab(label):
        ui.locator('.tools button').filter(has_text=label).first.click()
    def ask():
        tab('Questions for Will')
        q.wait_for()
    def close():
        q.get_by_text('Close',exact=True).click()
    for entry in ('home','work'):
        assert not page.locator('iframe').count()
        assert page.evaluate('document.documentElement.scrollWidth<=innerWidth')
        for label in ['Changed','Needs Will','Blocked elsewhere','Resume','Inactive','Who','Objectives','Evidence']:
            tab(label)
            assert ui.locator('.line').count(),label
        ask()
        assert 'unknown' in q.inner_text()
        close()
        tab('Needs Will')
        ui.locator('.line').first.click()
        dialog = ui.locator('dialog')
        assert 'Choose which' in dialog.locator('textarea').input_value()
        dialog.get_by_text('Copy continuation').click()
        assert dialog.get_by_text('Open issue').count()
        assert not dialog.locator('a[href*=claude]').count()
        dialog.get_by_text('Close').click()
        tab('Blocked elsewhere')
        ui.locator('.line').first.click()
        assert dialog.locator('a').count()==1
        assert dialog.locator('a').get_attribute('href')=='https://claude.ai/chat/example'
        with ctx.expect_page() as popup:
            dialog.get_by_text('Open thread').click()
        popup.value.get_by_text('Synthetic original thread').wait_for()
        popup.value.close()
        dialog.get_by_text('Close').click()
        if entry == 'home':
            assert not page.evaluate("localStorage.getItem('cascade.work.views.1')")
            tile.click()
            page.wait_for_url(SITE+'/work/')
            ui.locator('.line').first.wait_for()
    page.wait_for_function("() => localStorage.getItem('cascade.work.views.1')")
    assert 'github' not in page.evaluate("localStorage.getItem('cascade.work.views.1')")
    page.reload()
    ui.get_by_text('No matching',exact=False).wait_for()
    ui.get_by_label('Time window').select_option('previous')
    assert 'Reviewers tested' in ui.inner_text()
    ui.get_by_label('Time window').select_option('custom')
    ui.locator('input').first.fill(stamp(-14)[:10])
    assert 'Reviewers tested' in ui.inner_text()
    tree = page.locator('#outline')
    tree.get_by_role('button',name='Options for Review index').click()
    tree.get_by_role('button',name='Hide',exact=True).click()
    page.wait_for_function("() => !document.querySelector('[data-wo=a]')")
    page.evaluate((LESSONS/'check/owner_fixture.js').read_text()+'\nwindow.owner=ownerFixture(); WorkQuestions.bind(owner);')
    page.evaluate('owner.authorize(false)')
    ask()
    assert 'unknown' in q.inner_text() and 'synthetic' not in q.inner_text()
    close()
    page.evaluate('owner.authorize(true)')
    ask()
    assert 'Unclassified' in q.inner_text()
    cards=q.locator('article')
    assert 'Claude' in cards.nth(1).inner_text() and 'three' in cards.nth(1).inner_text()
    assert q.evaluate('el=>el.scrollWidth<=el.clientWidth')
    first=cards.first
    page.evaluate('owner.loseReceipt()')
    first.locator('textarea').fill('One part only')
    first.get_by_text('Partial answer').click()
    q.get_by_text('Result unknown',exact=False).wait_for()
    first.get_by_text('Partial answer').click()
    q.get_by_text('Recorded partial').wait_for()
    assert page.evaluate("owner.retrieve('one','Codex')")== 'One part only'
    assert not page.evaluate("owner.retrieve('one','Claude')")
    assert page.evaluate("owner.size()")==[4,1,1]
    close()
    tab('Needs Will')
    ui.locator('.line').first.click()
    dialog.get_by_text('Questions for Will').click()
    assert cards.count()==2 and 'partial' in first.inner_text()
    page.evaluate("owner.race('one')")
    first.get_by_text('Retain',exact=True).click()
    assert 'changed' in q.inner_text()
    for action,result in [('Ask for clarification','clarify'),('Correct','correct'),('Defer','defer'),('Retain','answer')]:
        first.locator('textarea').fill('Synthetic correction')
        first.get_by_text(action,exact=True).click()
        q.get_by_text('Recorded '+result).wait_for()
    assert 'Dismiss' not in q.inner_text()
    page.evaluate('window.backup=owner.backup();owner.advance(1)')
    assert not q.inner_text() and page.evaluate('owner.size()')==[4,1,0]
    page.evaluate("owner.stop('b');owner.reopen('b');owner.advance(6);owner.restore(backup)")
    assert page.evaluate('owner.size()')==[1,0,0]
    assert 'synthetic' not in page.evaluate("JSON.stringify([localStorage,sessionStorage])").lower()
    assert len(navigations)==2
    assert not errors,errors
    print(width,'PASS home, Work, protected fixture, source windows, GET only',len(requests))
    ctx.close()


if __name__=='__main__':
    with sync_playwright() as pw, tempfile.TemporaryDirectory() as tmp:
        subprocess.run([sys.executable, str(LESSONS/'build.py'),'--out',tmp],check=True)
        assert not list(Path(tmp).rglob('*fixture*'))
        browser=pw.chromium.launch(executable_path=shutil.which('chromium'))
        for width in (320,390):
            exercise(browser,Path(tmp),width)
        browser.close()
