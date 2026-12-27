/* The Explorer in a browser: what a reader does, on a desk and on a phone, light and dark, by mouse and by keyboard.
 *
 *   NODE_PATH=$(npm root -g) node Atlas/explorer/check.js [URL [--shots PREFIX] [--subject NAME] [--changed URL --was NAME]] [--masked DIR,…]
 *
 * URL is an Explorer over an edition with a graph (…/atlas/explorer/).  --changed is another one, over a copy in which the declaration
 * --was has another name: its links and the comments that name it must be shown as stale.  --masked: directories `graph.py room` made; the page
 * is given each alone, and must never count what the selection does not give as none, or as missing from the Lean.  Needs playwright with Chromium. */
const { chromium } = require('playwright');
const args = process.argv.slice(2), opt = n => { const i = args.indexOf('--' + n); return i < 0 ? null : args[i + 1]; };
const U = /^--/.test(args[0] || '--') ? null : args[0], shots = opt('shots'), other = opt('subject') || 'Causation';
let bad = 0, n = 0;
const ok = (c, what, more) => { n++; if (!c) bad++; console.log((c ? 'ok    ' : 'FAIL  ') + what + (more == null ? '' : '  · ' + String(more).slice(0, 220))); };
const DESK = { viewport: { width: 1440, height: 900 } }, PHONE = { viewport: { width: 390, height: 844 }, isMobile: true, hasTouch: true, deviceScaleFactor: 2 };

(async () => {
  const b = await chromium.launch(), errors = [];
  const page = async o => { const p = await (await b.newContext(o)).newPage(); p.on('pageerror', e => errors.push(e.message)); return p; };
  const go = async (p, u, hash, ready) => { await p.goto('about:blank'); await p.goto(u + hash); await (ready ? p.waitForSelector(`body[data-ready="${ready}"]`, { timeout: 60000 }) : p.waitForFunction(() => !document.getElementById('start').hidden)); await p.waitForTimeout(250); };
  const shot = async (p, name) => { if (shots) await p.screenshot({ path: shots + name + '.png' }); };
  const json = async (p, path) => p.evaluate(async x => { const c = JSON.parse(document.getElementById('atlas-config').textContent); const r = await fetch(c.graph + x); return r.json(); }, path);

  if (U) await full(b, errors, page, go, shot, json);
  for (const dir of (opt('masked') || '').split(',').filter(Boolean)) await selection(dir, page, go, shot);
  ok(errors.length === 0, 'no script error', errors.join(' | '));
  console.log(`${n - bad} of ${n} hold`); await b.close(); process.exit(bad || !n ? 1 : 0);
})().catch(e => { console.error(e); process.exit(2); });

/* a selection: the page beside its files and nothing else */
async function selection(dir, page, go, shot) {
  const fs = require('fs'), path = require('path'), at = path.basename(dir) + ': ', asked = [], json = f => JSON.parse(fs.readFileSync(path.join(dir, f), 'utf8'));
  const html = fs.readFileSync(path.join(__dirname, 'index.html'), 'utf8').replace('<head>', '<head><script id="atlas-config" type="application/json">{"graph":"./","directory":"./"}</script>');
  const srv = require('http').createServer((q, r) => { const f = path.join(dir, path.normalize(q.url.split('?')[0])); if (q.url === '/') { r.setHeader('content-type', 'text/html'); r.end(html); } else if (fs.existsSync(f) && fs.statSync(f).isFile()) r.end(fs.readFileSync(f)); else { r.statusCode = 404; r.end('{}'); } });
  await new Promise(r => srv.listen(0, '127.0.0.1', r)); const u = `http://127.0.0.1:${srv.address().port}/`;
  const man = json('manifest.json'), mods = json('modules.json').modules, ds = [], layers = man.layers.shown, hidden = ['statement', 'definition', 'proof'].filter(x => !layers.includes(x));
  const big = mods.map((m, k) => [m.name.split('.').filter(x => !/^Cascade(Memory)?$/.test(x))[0] || 'Cascade', m.count, k]).reduce((o, [t, c, k]) => { (o[t] = o[t] || { c: 0, ks: [] }).c += c; o[t].ks.push(k); return o; }, {});
  const [subject, s] = Object.entries(big).sort((a, b) => b[1].c - a[1].c)[0]; for (const k of s.ks) ds.push(...json(`m/${k}.json`).declarations);
  const p = await page(DESK); p.on('request', q => { if (!q.url().startsWith(u)) asked.push(q.url()); });
  /* sentences that say something about the Lean, or count as none what was not given */
  const FALSE = /Missing from the Lean|limits? and counterexamples? ·|\b0 (limits|open obligations)|open obligation|Open obligations \(|counterexamples and obstructions? \(|, 0 of them a limit|No opening question|No account of the subject|Only a name|(Modules|Objects) without an explanation|that explain themselves|does not explain it|Nothing in the corpus uses|Nothing else of Cascade|None is recorded|No open statement|No file uses|No worked case|in this subject\.|edition (has|does not have)|this edition|comments and titles of the Lean files|not established|stated as a question, now|None before the colon\.(?=[^]*Its statement is not given)/;
  const said = [], hear = async where => { const t = await p.evaluate(() => { document.querySelectorAll('details').forEach(d => { d.open = true; }); return new Promise(r => setTimeout(() => r(document.body.innerText), 150)); }); const m = FALSE.exec(t); if (m) said.push(where + ': …' + t.slice(Math.max(0, m.index - 60), m.index + 60).replace(/\s+/g, ' ')); return t; };
  await go(p, u, ''); await hear('front'); await p.fill('#ask', 'zyzzyva premise'); await p.keyboard.press('Enter'); await p.waitForFunction(() => /speaks of it/.test(document.getElementById('answers').innerText)); await hear('question');
  await go(p, u, '#d=No.such_name'); await hear('absent');
  await go(p, u, '#s=' + subject, subject); await shot(p, 'masked-' + path.basename(dir));
  const first = await p.innerText('#mast .counts'); await hear('account');
  ok(first === `${ds.length.toLocaleString('en')} declarations · ${s.ks.length} module${s.ks.length > 1 ? 's' : ''}`, at + 'the head counts only what is given', first);
  ok(await p.locator('#s-opening .gap .label', { hasText: 'Not given in this selection' }).count() === 1, at + 'the opening says what the selection does not give');
  for (const v of ['investigation', 'evidence', 'lists', 'coverage']) { await p.click(`.views [data-view=${v}]`); await hear(v); if (v === 'coverage') await shot(p, 'masked-coverage-' + path.basename(dir)); }
  const cov = await p.innerText('#view-coverage'), isObj = d => !/theorem|wanted|instance/.test(d.kind), row = (t, x) => new RegExp(t + '\\s+' + x.toLocaleString('en') + '\\b').test(cov);
  ok(row('Objects', ds.filter(isObj).length) && row('Results', ds.filter(d => d.kind === 'theorem').length) && row('kernel', ds.filter(d => d.established === 'proved' && d.kind === 'theorem').length), at + 'coverage counts what the files hold');
  for (const [w, t] of [['statement', 'The statement'], ['definition value', 'The value'], ['text', 'The Lean text']]) { const c = ds.filter(d => (d.missing || []).includes(w)).length; ok(c ? new RegExp(`${t} of ${c.toLocaleString('en')} declaration`).test(cov) : !cov.includes(t + ' of'), at + `coverage says how many lack: ${w}`, c); }
  const def = ds.find(d => isObj(d) && !d.doc && (d.missing || []).length) || ds.find(isObj), thm = ds.find(d => d.kind === 'theorem' && !d.used_by.length), q = ds.find(d => d.kind === 'wanted');
  for (const d of [def, thm, q].filter(Boolean)) {
    await go(p, u, '#s=' + subject + '&d=' + encodeURIComponent(d.name), subject); await p.waitForSelector('#panel h2'); const t = await hear('panel of ' + d.name), c = await p.innerText('#panel');
    ok(hidden.length ? /The selection does not give what/.test(c) && hidden.every(l => hidden.length === 3 || c.includes('a ' + l)) : !/The selection does not give what/.test(c), at + `${d.kind}: the panel says which uses are not given`, hidden.join(', ') || 'all given');
    if (d.kind === 'wanted' && !d.value) ok(/(What it asks|Its statement) is not given here/.test(c) && !/^open /m.test(c), at + 'wanted: neither called open nor shown as if it said what it asks');
    if (!d.sig) ok(/Its statement is not given here/.test(c), at + `${d.kind}: and that its statement is not`);
  }
  await go(p, u, '#s=' + subject + '&w=' + encodeURIComponent(def.name), subject); await hear('withdrawal');
  ok(layers.length ? /as far as uses are given/.test(await p.innerText('#impact-line')) : await p.locator('#impact').isHidden() && !await p.locator('[data-act=withdraw]').count(), at + (layers.length ? 'a withdrawal is qualified by what is given' : 'no withdrawal is offered where no use is given'));
  ok(!said.length, at + 'nothing not given is called none, or missing from the Lean', said.length ? said.length + ' places: ' + said.slice(0, 3).join(' | ') : null); said.slice(0, 20).forEach(x => console.log('        ' + x));
  ok(!asked.length, at + 'nothing is asked for outside the directory', asked[0]); await p.context().close(); srv.close();
}

async function full(b, errors, page, go, shot, json) {
  /* from a question */
  let p = await page(DESK); await go(p, U, '');
  const man = await json(p, 'latest/manifest.json'), names = (await json(p, 'latest/names.json')).names, mods = await json(p, 'latest/modules.json');
  ok((await p.innerText('#mast')).includes(man.revision.slice(0, 12)), 'the front names the revision');
  await shot(p, 'front');
  await p.keyboard.press('/'); await p.keyboard.type('What still stands when a premise is withdrawn?'); await p.keyboard.press('Enter');
  await p.waitForSelector('.found li');
  ok(/Subjects: .*Withdrawal/.test(await p.innerText('#answers')), 'a question typed in ordinary words finds the subject', (await p.innerText('#answers')).split('\n').filter(x => /Subjects/.test(x)));
  await shot(p, 'question');
  await p.click('#answers p a:text-is("Withdrawal")'); await p.waitForSelector('body[data-ready="Withdrawal"]');
  ok((await p.innerText('#s-opening')).includes('What still stands'), 'the subject opens from the question');
  ok(await p.locator('#s-opening .gap', { hasText: 'No opening question' }).count() === 1, 'the missing question of the Lean is shown, not written');
  await shot(p, 'withdrawal');
  ok(!/limit|counterexample/i.test(await p.innerText('#mast')), 'the head does not count limits: they are not recorded', await p.innerText('#mast .counts'));
  ok(/by its form/.test(await p.locator('.stmt.limit .status').first().innerText()) && await p.locator('.pill.role[title*="some limits do not have"]').count() > 0, 'a mark read from the form of a statement says so');

  /* the worked case */
  await go(p, U, '#s=Withdrawal&p=Examples.ShowerStain', 'Withdrawal'); await shot(p, 'shower');
  ok(await p.evaluate(() => { const s = document.getElementById('s-Examples.ShowerStain'), y = s.getBoundingClientRect().top; return y >= 0 && y < 200 && !!s.querySelector('.block.worked'); }), 'a link to the section of the shower and the stain lands there, marked as a worked case');
  const t = p.locator('.try', { hasText: 'excludes_immediate_iff' }), say = () => t.locator('.say').innerText();
  await t.scrollIntoViewIfNeeded(); const at = async v => { await t.locator(`input[value=${v}]`).click(); return say(); };
  ok(/holds\. 3 of the 3/.test(await say()), 'with every premise kept the exclusion holds, by three sets');
  ok(/holds\. 2 of the 3/.test(await at('report')), 'without the report, two are left');
  ok(/holds\. 1 of the 3/.test(await at('dryNextDay')), 'without the dry next day, one');
  await p.evaluate(() => scrollBy(0, 260)); await shot(p, 'shower-withdraw-premises');
  ok(/does not hold/.test(await at('meterDry')), 'without the dry meter as well, none, and it fails');

  /* withdrawing a statement: against the edges of the module files, followed here on their own */
  const root = 'Cascade.Withdrawal.survives_iff', first = mods.modules.map(m => m.first), mod = i => { let k = first.length - 1; while (first[k] > i) k--; return k; }, seen = new Map([[names.indexOf(root), 1]]), todo = [names.indexOf(root)], cache = {};
  while (todo.length) { const i = todo.pop(), k = mod(i); cache[k] = cache[k] || await json(p, `${man.revision}/m/${k}.json?view=${man.view}`); for (const [u] of cache[k].declarations.find(d => d.id === i).used_by) if (!seen.has(u)) { seen.set(u, 1); todo.push(u); } }
  const mine = i => mods.modules[mod(i)].name.startsWith('CascadeMemory.Withdrawal.');
  const here = [...seen.keys()].filter(i => mine(i)).length - 1, away = seen.size - 1 - here;
  await go(p, U, '#d=' + root, null).catch(() => {}); await p.waitForSelector('#panel h2'); await p.waitForTimeout(300);
  ok((await p.innerText('#panel h2')) === 'survives_iff', 'a link to one declaration opens it', await p.innerText('#mast h1'));
  await p.waitForSelector('body[data-ready="Withdrawal"]'); ok(await p.evaluate(() => { const c = document.querySelector('.stmt.sel'), y = c && c.getBoundingClientRect().top; return c && y >= 0 && y < innerHeight / 2; }), 'in its whole subject, at its place');
  await go(p, U, '#s=Withdrawal&d=' + root, 'Withdrawal'); await shot(p, 'panel');
  ok(/Stipulated premises \(2\)/.test(await p.innerText('#panel')), 'its two premises are listed', (await p.locator('#panel ul li code').allInnerTexts()).slice(0, 2));
  await p.click('#panel details[data-src] summary'); await p.waitForSelector('#panel pre.src');
  ok(/survives_iff/.test(await p.innerText('#panel pre.src')) && /:=/.test(await p.innerText('#panel pre.src')), 'the proof opens');
  const link = await p.getAttribute('#panel a.act', 'href');
  ok(link === `/atlas/lean/e/${man.revision}/#d=${encodeURIComponent(root)}`, 'and leads to the same declaration and revision in the Atlas', link);
  await p.click('[data-act=withdraw]'); await p.waitForSelector('#impact:not([hidden])'); await p.waitForTimeout(400);
  const line = await p.innerText('#impact-line');
  ok(line.includes(`${here} declarations need`) && line.includes(`${away} elsewhere`), `the withdrawal is the closure of the recorded uses: ${here} here, ${away} elsewhere`, line);
  const whole = mods.modules.filter(m => m.name.startsWith('CascadeMemory.Withdrawal.')).reduce((a, m) => a + m.count, 0), stands = +(/([\d,]+) stand/.exec(line) || [0, '0'])[1].replace(/,/g, '');
  ok(1 + here + stands === whole, 'withdrawn, affected and standing add up to the subject', `1 + ${here} + ${stands} = ${whole}`);
  ok(man.layers.exact || /stand, as far as uses are recorded/.test(line), 'and the count that stands is qualified where a use can be missing');
  ok(/does not establish necessity/.test(await p.innerText('#panel')), 'the page says what it does not establish');
  ok(await p.locator('.stmt.wd-stand').count() > 0 && await p.locator('.stmt.wd-hit').count() > 0 && await p.locator('#nav .flag').count() > 0, 'affected, standing and passages to reread are marked');
  const by = new Set(cache[mod(names.indexOf(root))].declarations.find(d => d.name === root).used_by.map(u => u[0]));
  const marks = await p.evaluate(() => [...document.querySelectorAll('.stmt.wd-hit')].map(s => [+s.dataset.id, s.querySelector('.wd-badge').textContent])), rows = await p.evaluate(() => [...document.querySelectorAll('#panel ul.refs')].slice(1).flatMap(u => [...u.querySelectorAll('li')]).filter(l => l.querySelector('a.decl')).map(l => [+l.querySelector('a.decl').dataset.id, l.textContent]));
  ok(marks.length && marks.every(([i, x]) => (by.has(i) ? /refers to it$/ : /through others$/).test(x)) && rows.length && rows.every(([i, x]) => (by.has(i) ? /directly, in its/ : /only through others/).test(x)), 'each affected statement is marked as referring to it, or only through others', `${marks.length} marks, ${rows.length} entries, ${by.size} direct`);
  await shot(p, 'withdrawn');
  for (const a of [p.locator('#panel ul.refs a.decl').nth(3), p.locator('#panel ul.refs a.decl').last()]) { const id = await a.getAttribute('data-id'); await a.click(); await p.waitForTimeout(200); ok(await p.evaluate(i => { const c = document.getElementById('d' + i), r = c && c.getBoundingClientRect(); return !!r && r.height > 0 && r.top >= 0 && r.top < innerHeight / 2; }, id), 'an affected name brings its statement into view', names[id]); await p.click('#panel [data-act=back]'); }
  const kept = await p.evaluate(() => location.hash); await go(p, U, kept, 'Withdrawal');
  ok((await p.innerText('#impact-line')) === line, 'the address keeps the withdrawal');
  await p.click('#impact-clear'); ok(await p.locator('#impact').isHidden() && await p.locator('.wd-hit').count() === 0, 'clearing it clears every mark');

  /* a hypothesis is not a reference: the open statements of the subject that some result assumes */
  for (const m of mods.modules.map((m, k) => k).filter(k => mods.modules[k].open && mods.modules[k].name.startsWith('CascadeMemory.Withdrawal.'))) for (const d of (await json(p, `${man.revision}/m/${m}.json?view=${man.view}`)).declarations.filter(d => d.wanted && (d.wanted.assumes || []).length)) {
    const refer = d.used_by.map(u => names[u[0]]), quiet = d.wanted.assumes.filter(n => !refer.includes(n)), short = n => n.split('.').pop(), li = n => p.locator('#panel li', { hasText: short(n) }).first();
    await go(p, U, '#s=Withdrawal&d=' + encodeURIComponent(d.name), 'Withdrawal'); const said = []; for (const n of d.wanted.assumes) said.push(await li(n).innerText());
    ok(d.wanted.assumes.every((n, i) => /as a hypothesis/.test(said[i]) && /without referring to it/.test(said[i]) === quiet.includes(n)) && !/Nothing in the corpus uses it/.test(await p.innerText('#panel')) && (!quiet.length || /which is not a reference to it/.test(await p.innerText('#panel'))), `${short(d.name)}: what assumes it is told from what refers to it`, said);
    await go(p, U, '#s=Withdrawal&w=' + encodeURIComponent(d.name), 'Withdrawal'); ok(new RegExp(`Results that take it as a hypothesis \\(${d.wanted.assumes.length}\\)`).test(await p.innerText('#panel')) && (!quiet.length || /does not refer to it/.test(await li(quiet[0]).innerText())), `${short(d.name)}: so does its withdrawal`);
  }
  await go(p, U, '#s=Withdrawal', 'Withdrawal');

  /* the readings */
  const open = () => p.evaluate(() => [...document.querySelectorAll('.stmt.open')].filter(x => x.offsetParent).length);
  await p.click('.views [data-view=mathematics]'); const none = await open(); await p.click('.views [data-view=investigation]'); const some = await open();
  ok(none === 0 && some === mods.modules.filter(m => m.name.startsWith('CascadeMemory.Withdrawal.')).reduce((a, m) => a + m.open, 0), 'open statements appear under Investigation', some); 
  await p.locator('.stmt.open').first().scrollIntoViewIfNeeded(); await shot(p, 'investigation');
  await p.click('.views [data-view=evidence]'); ok(await p.locator('.stmt .ev').first().isVisible(), 'how a statement is established appears under Evidence');
  await p.click('.views [data-view=lists]'); await shot(p, 'lists'); ok(/form of a limit[^]*some limits are missing and some entries are not limits/.test(await p.innerText('#view-lists')), 'lists: what is read from the form of a statement says so');
  await p.click('.views [data-view=coverage]'); await shot(p, 'coverage'); ok(/No observations/.test(await p.innerText('#view-coverage')), 'coverage says what cannot be generated');

  const place = () => p.evaluate(() => { const y = document.getElementById('bar').getBoundingClientRect().bottom + 24; return [...document.querySelectorAll('#account section')].filter(s => s.getBoundingClientRect().top <= y).pop()?.dataset.sec; }), tab = async v => { const r = await p.locator(`.views [data-view=${v}]`).boundingBox(); await p.mouse.click(r.x + r.width / 2, r.y + r.height / 2); await p.waitForTimeout(80); }, moved = [];
  for (const f of [.2, .5, .8]) { await tab('evidence'); await p.evaluate(f => scrollTo(0, document.documentElement.scrollHeight * f), f); await p.waitForTimeout(80); const a = await place(); for (const [v, w] of [['lists', 'evidence'], ['coverage', 'mathematics']]) { await tab(v); await tab(w); if (await place() !== a) moved.push(`${a} → ${await place()}`); } }
  ok(!moved.length, 'a tab and back is the same section', moved.join('; ') || null);

  /* the keyboard */
  await p.click('.views [data-view=mathematics]'); await p.keyboard.press('/'); ok(await p.evaluate(() => document.activeElement.id === 'q'), '/ goes to the search');
  await p.keyboard.type('exclusion_survives_iff'); await p.waitForSelector('#hits li'); await shot(p, 'search'); await p.keyboard.press('ArrowDown'); await p.keyboard.press('ArrowUp'); await p.keyboard.press('Enter');
  ok((await p.innerText('#panel h2')) === 'exclusion_survives_iff' && await p.evaluate(() => document.activeElement.id === 'panel'), 'Enter opens the first match and moves the focus there');
  await p.keyboard.press('Escape'); ok(await p.evaluate(() => document.activeElement.classList.contains('stmt') && !document.body.classList.contains('panel-open')), 'Escape closes it and returns to the statement');
  await p.keyboard.press('Enter'); ok((await p.innerText('#panel h2')) === 'exclusion_survives_iff', 'Enter on a statement opens it');
  await p.keyboard.press('Escape'); await p.fill('#q', ''); await p.keyboard.type('qqzz'); ok(/Nothing matches/.test(await p.innerText('#hits')), 'an empty search says so'); await p.fill('#q', ''); await p.keyboard.press('Escape');

  const at2 = () => p.evaluate(() => { const a = document.activeElement; return a.closest('#nav') ? 'nav' : a.closest('.views') ? 'views' : a.id || a.tagName; });
  await go(p, U, ''); await p.keyboard.press('Tab'); await p.keyboard.press('Enter'); await p.keyboard.press('Tab'); ok(await at2() === 'ask', 'on the front, skipping to the text leads to the question', await at2());
  await p.locator('.subjects a', { hasText: /^Withdrawal$/ }).focus(); await p.keyboard.press('Enter'); await p.waitForSelector('body[data-ready="Withdrawal"]'); await p.waitForTimeout(200); const order = []; for (let i = 0; i < 8; i++) { await p.keyboard.press('Tab'); order.push(await at2()); }
  ok(order.includes('views') && !order.slice(0, order.indexOf('views')).includes('nav'), 'in a subject opened by keyboard the tabs come before the sections', order);
  await go(p, U, '#s=Withdrawal', 'Withdrawal'); await p.keyboard.press('Tab'); await p.keyboard.press('Enter'); await p.waitForTimeout(200); ok(await at2() === 'main' && await p.isVisible('#account'), 'and skipping to the text stays in it', await at2());

  /* another subject, the same code */
  await go(p, U, '#s=' + other, other); await shot(p, 'second');
  ok(await p.locator('.stmt').count() > 10, `${other}: composed`, (await p.innerText('#mast .counts')));
  await p.click('.views [data-view=coverage]'); await shot(p, 'second-coverage'); console.log('      ' + (await p.locator('.gapline summary').allInnerTexts()).join('; '));
  await p.click('.views [data-view=mathematics]'); if (await p.locator('.try').count()) { await p.locator('.try').last().scrollIntoViewIfNeeded(); await shot(p, 'second-worked'); }

  /* what is not there */
  await go(p, U, '#d=Cascade.Withdrawal.no_such_thing'); ok(/Not in this edition/.test(await p.innerText('#mast')) && /does not guess/.test(await p.innerText('#start')), 'a name this edition does not have is said to be missing');
  await go(p, U, '#s=Withdrawal&p=Gone.Section&w=Cascade.no_such_thing', 'Withdrawal'); ok(await p.locator('.stale-link').count() === 1, 'so are a missing section and a missing withdrawal', await p.innerText('.stale-link'));
  const r = await p.goto(U + 'e/' + 'd'.repeat(40) + '/'); ok(r.status() === 410, 'a revision that is not served answers 410');
  await go(p, U + 'e/' + man.revision + '/', '#s=Withdrawal', 'Withdrawal'); ok((await p.innerText('#mast')).includes(man.revision.slice(0, 12)), 'the served revision has an address of its own');
  await p.route('**/graph/**/m/*.json*', x => x.fulfill({ status: 410, contentType: 'application/json', body: '{"ok":false,"gone":true,"error":"refreshed","revision":"' + man.revision + '"}' }));
  await go(p, U, '#s=Withdrawal'); await p.waitForFunction(() => /not served now/.test(document.getElementById('mast').innerText)); ok(true, 'a refresh in the middle is said, and nothing takes its place'); await p.unroute('**/graph/**/m/*.json*');
  await p.route('**/graph/latest/manifest.json', x => x.fulfill({ status: 404, contentType: 'application/json', body: '{"ok":false,"error":"the served edition has no declaration graph"}' }));
  await go(p, U, ''); ok(/no declaration graph/.test(await p.innerText('#start')), 'an edition without a graph is said');

  /* words from the corpus are never markup */
  p = await page(DESK); await p.addInitScript(() => { window.ran = 0; });
  await p.route('**/graph/**/m/*.json*', async x => { const r = await x.fetch(), j = await r.json(); j.declarations.forEach(d => { if (d.kind === 'theorem') d.axioms = ['<img src=x onerror="ran++">']; }); await x.fulfill({ response: r, json: j }); });
  await go(p, U, '#s=Withdrawal&v=evidence', 'Withdrawal'); await p.waitForTimeout(500); ok(await p.evaluate(() => ran === 0 && !document.querySelector('.ev img')) && /axioms </.test(await p.locator('.stmt .ev', { hasText: 'axioms' }).first().innerText()), 'markup in the name of an axiom is shown as text');

  /* dark, and a phone */
  for (const [o, name] of [[{ ...DESK, colorScheme: 'dark' }, 'dark'], [PHONE, 'phone'], [{ ...PHONE, colorScheme: 'dark' }, 'phone-dark']]) {
    p = await page(o); await go(p, U, ''); await shot(p, name + '-front');
    await go(p, U, '#s=Withdrawal&p=Examples.ShowerStain', 'Withdrawal'); await shot(p, name + '-shower');
    ok(await p.evaluate(() => document.documentElement.scrollWidth <= innerWidth), name + ': nothing runs off the side');
    await go(p, U, '#s=Withdrawal&w=' + root, 'Withdrawal'); await shot(p, name + '-withdrawn');
    if (name !== 'dark') {
      ok(await p.evaluate(() => { const v = document.querySelector('.views').getBoundingClientRect(); return [...document.querySelectorAll('.views button')].every(x => { const r = x.getBoundingClientRect(); return r.left >= 0 && r.right <= innerWidth; }) && v.width > 0; }), name + ': every reading fits on the screen');
      await p.locator('#panel [data-act=close]').tap(); await p.locator('#toc-btn').tap(); ok(await p.locator('#nav').isVisible(), name + ': the contents open'); await shot(p, name + '-contents');
      await p.locator('#nav a[data-sec=Core]').tap(); ok(await p.locator('#nav').isHidden(), name + ': and close on a choice');
      await p.locator('section[data-sec=Core] .stmt').first().tap(); ok(await p.locator('#panel').isVisible(), name + ': a statement opens in a sheet'); await shot(p, name + '-statement');
      const small = await p.evaluate(() => [...document.querySelectorAll('.views button, #toc-btn, #panel button, #panel a.act')].filter(x => x.offsetParent && x.getBoundingClientRect().height < 24).length); ok(small === 0, name + ': nothing to tap is under 24 pixels high', small);
    }
  }

  /* a changed copy */
  const changed = opt('changed'), was = opt('was');
  if (changed) {
    p = await page(DESK); await go(p, changed, '#d=' + was); await shot(p, 'changed-link');
    ok(/Stale link/.test(await p.innerText('#start')), 'changed copy: a link to the old name is stale, and no other is put in its place');
    const short = was.split('.').pop(), mine = names.indexOf(was), home = mods.modules[mod(mine)].name.split('.').slice(1);
    await go(p, changed, '#s=' + home[0] + '&p=' + home.slice(1).join('.'), home[0]); await shot(p, 'changed-section');
    ok((await p.locator('code.stale', { hasText: short }).count()) > 0, 'changed copy: the comment that names it is marked');
    ok(/not the newest/.test(await p.innerText('#mast')), 'changed copy: an edition that is not current says so');
    await p.click('.views [data-view=coverage]'); const g = p.locator('.gapline', { hasText: 'match nothing here' }); await g.locator('summary').click(); await g.scrollIntoViewIfNeeded(); await shot(p, 'changed-coverage');
    ok((await g.innerText()).includes(short), 'changed copy: coverage lists the new gap', (await g.innerText()).split('\n').filter(x => x.includes(short)));
    p = await page(DESK); await go(p, U, '#s=' + home[0], home[0]); ok(!(await p.locator('code.stale', { hasText: short }).count()), 'and the unchanged edition has no such gap');
  }
}
