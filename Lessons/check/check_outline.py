"""Offline signed-out Chromium exercises of the Work layout and source boundary."""
import shutil
from pathlib import Path

from playwright.sync_api import sync_playwright

SITE = 'https://cascadelab.dev/work/'
WORK = Path(__file__).resolve().parents[1] / 'work'
A = dict(id='a', title='Review index', source='registry', stage='open', parent='g',
         assignment='reviewer', depends=['b'], issue='https://github.com/owner/project/issues/10')
B = dict(id='b', title='Update index', source='registry', stage='open', parent='g',
         links=[dict(url='https://example.org/report', kind='evidence')])
G = dict(id='g', title='Index', group=True)


def exercise(browser, width):
    data = dict(items=[G, A.copy(), B], events=[], editing=True, sources=[dict(id='registry')])
    item = data['items'][1]
    failures = []

    def respond(route):
        assert route.request.method == 'GET'
        assert route.request.url.startswith(SITE)
        name = route.request.url[len(SITE):] or 'index.html'
        if name == 'feed.json':
            route.fulfill(json=data)
        else:
            assert name in ('index.html', 'work.css', 'outline.css', 'work.js', 'outline.js', 'questions.js')
            route.fulfill(path=WORK / name)

    def visit(context):
        page = context.new_page()
        page.set_default_timeout(3000)
        page.on('pageerror', lambda error: failures.append(str(error)))
        page.route('**/*', respond)
        page.goto(SITE)
        page.locator('.wo-list').wait_for()
        return page

    context = browser.new_context(viewport=dict(width=width, height=720), has_touch=True, is_mobile=True)
    page = visit(context)
    tree = page.locator('#outline')
    dialog = tree.locator('dialog')

    def click(label):
        tree.get_by_role('button', name=label, exact=True).click()
        page.evaluate("new Promise(r => navigator.locks.request('cascade.work.layout.1', () => r()))")

    def menu(title, action):
        click('Options for ' + title)
        click(action)

    def fits():
        assert page.evaluate('document.documentElement.scrollWidth <= innerWidth')
        if dialog.is_visible():
            assert dialog.evaluate('el => el.scrollWidth <= el.clientWidth')

    def reload():
        page.reload()
        tree.locator('.wo-list').wait_for()
        fits()

    fits()
    click('+ Add')
    dialog.get_by_label('Name').fill('New objective')
    click('Add')
    menu('New objective', 'Add child')
    dialog.get_by_label('Kind').select_option('task')
    dialog.get_by_label('Name').fill('Child')
    click('Add')
    tree.get_by_label('Complete Child').check()
    page.wait_for_function("() => document.querySelector('[data-wo^=local-]').innerText.includes('open')")
    menu('Update index', 'Edit')
    dialog.get_by_label('Personal notes').fill('<img onerror=alert(1)>')
    dialog.get_by_label('Depends on', exact=True).select_option('a')
    click('Link · Depends on')
    dialog.get_by_label('Contributes to', exact=True).select_option(label='New objective')
    click('Link · Contributes to')
    dialog.get_by_label('Local alias').fill('Check')
    fits()
    click('Save')
    assert tree.get_by_text('Dependency cycle', exact=False).count() == 2
    assert tree.locator('img').count() == 0
    menu('Check', 'Links')
    click('Add destination')
    address = dialog.get_by_label('Original HTTPS address').last
    address.fill('https://claude.ai.example.org/private')
    click('Save links')
    dialog.get_by_role('alert').wait_for()
    address.fill('https://claude.ai/chat/example')
    dialog.get_by_label('Link label').last.fill('Test conversation')
    fits()
    click('Save links')
    reload()
    click('Check')
    details = page.locator('#catchup dialog')
    assert details.get_by_text('Open thread').get_attribute('href') == 'https://claude.ai/chat/example'
    assert details.get_by_text('New objective').count() == 1
    details.get_by_text('Close', exact=True).click()
    menu('Check', 'Links')
    dialog.get_by_label('Original HTTPS address').last.fill('https://example.org/repaired')
    dialog.get_by_label('Link label').last.fill('Repaired')
    click('Save links')
    menu('Check', 'Links')
    dialog.get_by_text('Remove', exact=True).last.click()
    click('Save links')
    click('Check')
    assert details.get_by_text('Open thread').count() == 0
    details.get_by_text('Close', exact=True).click()

    # A dropped pointer or cancelled menu must not change the stored tree.
    def saved():
        return page.evaluate("JSON.parse(localStorage.getItem('cascade.work.layout.1'))")

    before = saved()
    grip = tree.locator('[data-wo="b"] .wo-grip')
    grip.scroll_into_view_if_needed()
    box = grip.bounding_box()
    page.mouse.move(box['x']+10, box['y']+10)
    page.mouse.down()
    page.keyboard.press('Escape')
    page.mouse.up()
    menu('Index', 'Move')
    assert not dialog.get_by_label('Place under').locator('option[value="a"]').count()
    click('Cancel')
    assert saved() == before
    # Drop in the center to nest, then verify keyboard parity.
    grip.scroll_into_view_if_needed()
    box = grip.bounding_box()
    destination = tree.locator('[data-wo="a"]').bounding_box()
    page.mouse.move(box['x']+10, box['y']+10)
    page.mouse.down()
    page.mouse.move(destination['x']+20, destination['y']+destination['height']/2, steps=8)
    page.mouse.up()
    page.wait_for_function("() => JSON.parse(localStorage.getItem('cascade.work.layout.1')).prefs['@b'].parent === 'a'")
    click('Undo')
    grip.press('ArrowRight')
    page.wait_for_function("() => JSON.parse(localStorage.getItem('cascade.work.layout.1')).prefs['@b'].parent === 'a'")
    click('Undo')
    assert saved()['prefs']['@b'].get('parent') is None
    menu('Check', 'Move')
    dialog.get_by_label('Place under').select_option('a')
    dialog.get_by_role('button', name='Move', exact=True).click()
    reload()
    assert saved()['prefs']['@b']['parent'] == 'a'
    assert saved()['prefs']['@b']['depends'] == ['a']
    assert 'assignment' not in saved()['prefs']['@b']
    click('Collapse Review index')
    reload()
    assert tree.locator('[data-wo="b"]').count() == 0
    click('Expand all')

    menu('Review index', 'Hide')
    item.update(title='Reworded title', updated='2027-01-02T00:00:00Z')
    data['items'].reverse()
    reload()
    assert tree.locator('[data-wo="a"]').count() == 0
    tree.get_by_label('Show', exact=True).select_option('Hidden')
    tree.get_by_label('Search work').fill('reworded')
    menu('Reworded title', 'Unhide')
    tree.get_by_label('Search work').fill('')
    tree.get_by_label('Show', exact=True).select_option('Active')
    for update in (dict(stage='review'), dict(assignment='new reviewer'), dict(blocked=True),
                   dict(owner=True), dict(project='project'), dict(change='reopen'), dict(parent=None)):
        menu('Reworded title', 'Hide')
        item.update(**update)
        reload()
        tree.locator('[data-wo="a"]').get_by_text('Restored', exact=False).wait_for()
    other = visit(context)
    click('Collapse all')
    other.get_by_role('button', name='Collapse all').click()
    other.get_by_text('Your layout changed', exact=False).wait_for()
    fresh = browser.new_context()
    stranger = visit(fresh)
    assert not stranger.locator('#outline').get_by_text('New objective').count()
    fresh.close()
    context.close()
    assert not failures, failures
    print('PASS', width)


if __name__ == '__main__':
    with sync_playwright() as pw:
        browser = pw.chromium.launch(executable_path=shutil.which('chromium'))
        for width in (320, 390):
            exercise(browser, width)
        browser.close()
