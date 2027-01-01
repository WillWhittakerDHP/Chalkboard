"use strict";
// Only browser preferences and locally authored items are stored. Never cache
// the feed or keep a second copy of upstream links after their withdrawal.
window.WorkOutline = function (root, records, {open, changed, safe, editing}) {
  const key = 'cascade.work.layout.1';
  const blank = () => ({rev: '', prefs: {}, personal: [], order: {}, folded: [], filter: 'Active'});
  const read = () => JSON.parse(localStorage.getItem(key)) || blank();
  const pref = (state, id) => state.prefs['@' + id] ||= {};
  const source = new Map(records.map(r => [r.id, r]));
  const restored = new Set();
  const distinct = list => [...new Set(list)];
  const closed = row => /^(closed|stopped|resolved|done|landed|completed|deployed|verified)$/i.test(row.stage);
  const notice = node('div', '', 'wo-notice');
  notice.setAttribute('role', 'status');
  let layout, undo, rows, groups, drag, filter, query = '';
  try { layout = read(); }
  catch {
    layout = blank();
    notice.textContent = 'Storage unavailable. This outline is read only.';
    editing = false;
  }
  filter = layout.filter;

  function node(tag, text = '', cls = '') {
    const el = document.createElement(tag);
    el.className = cls;
    el.textContent = text;
    return el;
  }
  function button(text, fn, title = '') {
    const el = node('button', text);
    el.type = 'button';
    el.onclick = fn;
    if (title) {
      el.title = title;
      el.setAttribute('aria-label', title);
    }
    return el;
  }
  function select(label, options, value) {
    const el = node('select');
    el.setAttribute('aria-label', label);
    for (const [id, text] of options) el.add(new Option(text, id));
    if (value != null) el.value = value;
    return el;
  }
  function field(label, value = '', tag = 'input') {
    const el = node(tag);
    el.setAttribute('aria-label', label);
    el.placeholder = label;
    el.value = value;
    el.maxLength = tag === 'textarea' ? 4000 : 240;
    return el;
  }

  // Source identity includes the opening. Compare lifecycle facts, never titles,
  // timestamps or the position among siblings. Retain local placement separately.
  function baseline(item) {
    const assignment = Array.isArray(item.assignment)
      ? distinct(item.assignment).sort() : item.assignment;
    return {
      // A title edit may switch a heuristic display group.
      facts: JSON.stringify([item.parent?.startsWith('group:') ? null : item.parent,
        item.project, assignment, item.stage, item.change]),
      blocked: !!item.blocked, owner: !!item.owner
    };
  }
  function reconcile(state) {
    let dirty = false;
    for (const item of source.values()) {
      const p = state.prefs['@' + item.id];
      if (!p?.hidden) continue;
      const old = p.hidden, now = baseline(item);
      if (old.facts !== now.facts || now.blocked && !old.blocked || now.owner && !old.owner) {
        delete p.hidden;
        restored.add(item.id);
        dirty = true;
      } else if (old.owner !== now.owner || old.blocked !== now.blocked) {
        Object.assign(old, now);
        dirty = true;
      }
    }
    return dirty;
  }
  const hidden = id => !!layout.prefs['@' + id]?.hidden;

  // Apply edits to a copy. An interrupted drag or a failed save cannot partially
  // reparent an item. Serialize cooperating tabs and refuse older revisions.
  function save(edit, after, mode = 'edit') {
    const expected = layout.rev;
    function write() {
      try {
        if (read().rev !== expected || layout.rev !== expected) {
          return warn('Your layout changed in another tab. Reload before editing.');
        }
        const next = structuredClone(layout);
        edit(next);
        next.rev = crypto.randomUUID();
        if (mode === 'undo') next.filter = filter;
        localStorage.setItem(key, JSON.stringify(next));
        if (mode === 'edit') undo = layout;
        if (mode === 'undo') undo = null;
        layout = next;
      } catch {
        return warn('Could not save on this device. Your last saved layout is unchanged.');
      }
      if (mode === 'automatic') return;
      notice.textContent = '';
      dialog.close();
      rebuild();
      draw();
      changed();
      after?.();
    }
    if (navigator.locks) navigator.locks.request(key, write);
    else write();
  }
  function warn(text) {
    (dialog.open ? warning : notice).textContent = text;
  }

  function cyclic(id, parent) {
    const seen = new Set([id]);
    while (parent && rows.has(parent)) {
      if (seen.has(parent)) return true;
      seen.add(parent);
      parent = rows.get(parent).parent;
    }
    return false;
  }
  function dependencyCycles() {
    const path = new Set(), done = new Set();
    function visit(id) {
      if (path.has(id)) {
        const stack = [...path];
        for (const x of stack.slice(stack.indexOf(id))) rows.get(x).cycle = true;
      } else if (rows.has(id) && !done.has(id)) {
        path.add(id);
        rows.get(id).depends.forEach(visit);
        path.delete(id);
        done.add(id);
      }
    }
    rows.forEach(r => visit(r.id));
  }
  function linkKey(link) {
    if (link.id) return link.id;
    // Only a local matching hint for label and visibility preferences.
    let h = 0;
    for (const c of link.url) h = (Math.imul(31, h) + c.charCodeAt(0)) | 0;
    return String(h);
  }
  function sourceLinks(item, p) {
    return (item.links || []).filter(link => safe(link.url) && !p.omit?.includes(linkKey(link)))
      .map(link => ({...link, label: p.labels?.['@' + linkKey(link)] || link.label}));
  }
  function rebuild() {
    rows = new Map();
    groups = new Map();
    for (const item of [...source.values(), ...layout.personal]) {
      const p = layout.prefs['@' + item.id] || {};
      const row = {...item, title: p.alias || item.title, sourceTitle: item.title,
        parent: p.parent ?? item.parent ?? '', note: p.note, restored: restored.has(item.id),
        links: [...sourceLinks(item, p), ...(p.links || []).filter(l => safe(l.url))]};
      for (const type of ['depends', 'contributes', 'related']) {
        row[type] = distinct([...(item[type] || []), ...(p[type] || [])]);
      }
      rows.set(item.id, row);
    }
    for (const row of rows.values()) {
      if (!rows.has(row.parent) || cyclic(row.id, row.parent)) row.parent = '';
      if (!groups.has(row.parent)) groups.set(row.parent, []);
      groups.get(row.parent).push(row.id);
    }
    for (const [parent, ids] of groups) {
      const order = new Map((layout.order['@' + parent] || []).map((id, i) => [id, i]));
      ids.sort((a,b) => (order.get(a) ?? Infinity) - (order.get(b) ?? Infinity));
    }
    dependencyCycles();
  }
  const siblings = parent => groups.get(parent) || [];
  const choices = items => items.map(r => [r.id, r.title + (r.commission ? ' · ' + r.commission : '')]);
  function relocate(state, id, parent, before) {
    pref(state, id).parent = parent;
    const order = siblings(parent).filter(x => x !== id);
    order.splice(before && order.includes(before) ? order.indexOf(before) : order.length, 0, id);
    state.order['@' + parent] = order;
    state.folded = state.folded.filter(x => x !== parent);
  }
  function move(id, parent, before) {
    if (cyclic(id, parent) || id === before) return warn('Choose a destination outside this branch.');
    save(state => relocate(state, id, parent, before), () => locate(id));
  }
  function shortcut(event, row) {
    const {id, parent} = row, peers = siblings(parent), i = peers.indexOf(id);
    if (!event.key.startsWith('Arrow')) return;
    event.preventDefault();
    if (event.key === 'ArrowUp' && i > 0) move(id, parent, peers[i-1]);
    if (event.key === 'ArrowDown' && i < peers.length - 1) move(id, parent, peers[i+2]);
    if (event.key === 'ArrowRight' && i > 0) move(id, peers[i-1]);
    if (event.key === 'ArrowLeft' && parent) {
      const grand = rows.get(parent).parent, list = siblings(grand);
      move(id, grand, list[list.indexOf(parent)+1]);
    }
  }

  // Drag uses pointer capture. Only a release on a valid target edits the tree.
  function cancel() {
    if (!drag) return;
    cancelAnimationFrame(drag.frame);
    drag.target?.removeAttribute('data-drop');
    drag = null;
    notice.classList.remove('wo-drag');
    notice.textContent = '';
  }
  function track() {
    const {x, y, id} = drag;
    const speed = y < 56 ? -9 : y > innerHeight - 56 ? 9 : 0;
    if (speed) window.scrollBy(0, speed);
    drag.target?.removeAttribute('data-drop');
    const el = document.elementFromPoint(x, y)?.closest('[data-wo]');
    drag.target = null;
    if (el && list.contains(el) && el.dataset.wo !== id) {
      const target = rows.get(el.dataset.wo);
      const box = el.getBoundingClientRect();
      const within = (y-box.top) / box.height;
      const drop = within < .3 ? 'before' : within > .7 ? 'after' : 'inside';
      const parent = drop === 'inside' ? target.id : target.parent;
      if (!cyclic(id, parent)) {
        const peers = siblings(parent);
        drag.before = drop === 'inside' ? '' : drop === 'before' ? target.id : peers[peers.indexOf(target.id)+1];
        drag.parent = parent;
        drag.target = el;
        el.dataset.drop = drop;
      }
    }
    drag.frame = requestAnimationFrame(track);
  }
  function handle(row) {
    const el = button('⠿', () => {}, 'Move ' + row.title + ' with arrow keys or drag');
    el.className = 'wo-grip';
    el.onkeydown = e => shortcut(e, row);
    el.onpointerdown = e => {
      if (e.button || drag || !e.isPrimary) return;
      el.setPointerCapture(e.pointerId);
      drag = {id: row.id, pointer: e.pointerId, x: e.clientX, y: e.clientY};
      notice.classList.add('wo-drag');
      notice.textContent = 'Drop above, inside or below a row. Escape cancels.';
      track();
    };
    el.onpointermove = e => {
      if (drag?.pointer === e.pointerId) Object.assign(drag, {x: e.clientX, y: e.clientY});
    };
    el.onpointerup = e => {
      if (drag?.pointer !== e.pointerId) return;
      cancelAnimationFrame(drag.frame);
      Object.assign(drag, {x:e.clientX, y:e.clientY});
      track();
      const {id, target, parent, before} = drag;
      cancel();
      if (target && before !== id && target.contains(document.elementFromPoint(e.clientX, e.clientY))) {
        move(id, parent, before);
      }
    };
    el.onpointercancel = el.onlostpointercapture = cancel;
    return el;
  }
  window.addEventListener('blur', cancel);
  document.addEventListener('visibilitychange', cancel);
  document.addEventListener('keydown', e => { if (e.key === 'Escape') cancel(); });

  const dialog = node('dialog'), warning = node('div', '', 'wo-notice');
  warning.setAttribute('role', 'alert');
  function panel(title, fields, submit, action) {
    const form = node('form');
    warning.textContent = '';
    const apply = node('button', action, 'wo-primary');
    form.onsubmit = e => { e.preventDefault(); submit(); };
    form.append(node('h3', title), ...fields, warning, bar(apply, button('Cancel', () => dialog.close())));
    dialog.replaceChildren(form);
    if (!dialog.open) dialog.showModal();
  }
  function bar(...children) {
    const el = node('div', '', 'wo-bar');
    el.append(...children);
    return el;
  }
  function add(parent = '') {
    const title = field('Name'), kind = select('Kind', [['objective','Objective'],['task','Task'],['idea','Idea']]);
    title.required = true;
    const where = select('Place under', [['','Top level'], ...choices([...rows.values()])], parent);
    panel('Add on this device', [kind, title, 'Place under', where], () => {
      if (!title.value.trim()) return warn('Enter a name.');
      const id = 'local-' + crypto.randomUUID();
      save(state => {
        state.personal.push({id, source:'local', local:true, title:title.value.trim(),
          kind:kind.value, stage:kind.value === 'idea' ? 'idea' : 'open'});
        relocate(state, id, where.value);
      }, () => focus(id));
    }, 'Add');
  }
  function moveMenu(row) {
    const targets = [...rows.values()].filter(r => !cyclic(row.id, r.id));
    const parent = select('Place under', [['','Top level'], ...choices(targets)], row.parent);
    const before = select('Insert before', []);
    function options() {
      before.replaceChildren(new Option('At the end',''));
      for (const id of siblings(parent.value)) {
        if (id !== row.id) before.add(new Option(rows.get(id).title, id));
      }
    }
    parent.onchange = options;
    options();
    panel('Move ' + row.title, ['Place under', parent, 'Insert before', before],
      () => move(row.id, parent.value, before.value), 'Move');
  }
  function edit(row) {
    const {id} = row;
    const draft = structuredClone(layout.prefs['@'+id] || {});
    const alias = field(row.local ? 'Name' : 'Local alias', row.local ? row.title : draft.alias);
    const note = field('Personal notes', draft.note, 'textarea');
    const fields = [alias, note];
    if (!row.local) fields.unshift('Source · ' + row.sourceTitle);
    for (const [type, label] of [['contributes','Contributes to'],['depends','Depends on'],['related','Related']]) {
      const links = node('div'), targets = [...rows.values()].filter(r => r.id !== id);
      const picker = select(label, [['',label], ...choices(targets)]);
      function refresh() {
        links.replaceChildren();
        for (const target of draft[type] || []) {
          links.append(button('× ' + (rows.get(target)?.title || 'Unavailable item'), () => {
            draft[type] = draft[type].filter(x => x !== target);
            refresh();
          }));
        }
      }
      refresh();
      fields.push(bar(picker, button('Link', () => {
        if (picker.value) draft[type] = distinct([...(draft[type] || []), picker.value]);
        picker.value = '';
        refresh();
      }, 'Link · ' + label)), links);
    }
    panel('Edit on this device', fields, () => {
      const title = alias.value.trim();
      if (row.local && !title) return warn('Enter a name.');
      save(state => {
        const p = pref(state, id);
        if (row.local) state.personal.find(r => r.id === id).title = title;
        else p.alias = title;
        p.note = note.value.trim();
        for (const type of ['contributes','depends','related']) p[type] = draft[type] || [];
      });
    }, 'Save');
  }

  function destinations(row) {
    const draft = structuredClone(layout.prefs['@'+row.id] || {});
    const upstream = source.get(row.id) || {};
    const cards = node('div', '', 'wo-cards');
    const entries = [];
    function card(link = {}, original = false) {
      const block = node('div', '', 'wo-card');
      const label = field('Link label', link.label);
      const url = field('Original HTTPS address', link.url);
      url.maxLength = 2048;
      const kind = select('Destination', [['thread','Original thread'],['evidence','Evidence'],
        ['preview','Preview'],['website','Website']], link.kind || 'thread');
      const role = field('Role or purpose', link.role);
      const previous = select('Session', [['current','Current'],['previous','Previous']],
        link.previous ? 'previous' : 'current');
      if (original) {
        // Only label and visibility are overrides. Repairing a URL creates a local destination.
        role.disabled = previous.disabled = kind.disabled = true;
        url.oninput = () => { role.disabled = previous.disabled = kind.disabled = url.value === link.url; };
      }
      block.append(original ? 'Source link' : 'On this device', label, url, bar(kind, previous), role,
        button('Remove', () => block.remove()));
      cards.append(block);
      entries.push({block, label, url, role, kind, previous, link, original});
    }
    for (const link of sourceLinks(upstream, draft)) card(link, true);
    for (const link of draft.links || []) card(link);
    const plus = button('Add destination', () => { card(); entries.at(-1).url.focus(); });
    const reset = button('Restore source links', () => {
      delete draft.labels;
      delete draft.omit;
      for (const entry of entries) if (entry.original) entry.block.remove();
      for (const entry of entries) entry.original = false;
      for (const link of sourceLinks(upstream, draft)) card(link, true);
    });
    panel('Links on this device', ['Use the original conversation address. Access depends on your login.',
      cards, bar(plus, reset)], () => {
      const links = [], omit = new Set(draft.omit || []), labels = {...draft.labels};
      for (const entry of entries) {
        const {block, link, original} = entry;
        const url = entry.url.value.trim(), label = entry.label.value.trim();
        if (original) {
          const key = linkKey(link);
          if (!cards.contains(block) || url !== link.url) omit.add(key);
          else {
            if (label !== (link.label || '')) labels['@'+key] = label;
            continue;
          }
        }
        if (!cards.contains(block)) continue;
        if (!safe(url)) {
          entry.url.focus();
          return warn('Use a direct HTTPS link without credentials or access tokens.');
        }
        links.push({url, label, kind: entry.kind.value, role:entry.role.value.trim(),
          previous:entry.previous.value === 'previous', provider:new URL(url).hostname, local:true});
      }
      save(state => Object.assign(pref(state, row.id), {links, omit:[...omit], labels}));
    }, 'Save links');
  }

  function menu(row) {
    const {id} = row;
    const hide = button(hidden(id) ? 'Unhide' : 'Hide', () => {
      save(state => {
        const p = pref(state, id);
        if (p.hidden) delete p.hidden;
        else p.hidden = {...baseline(source.get(id) || row), parent:row.parent,
          position:siblings(row.parent).indexOf(id), stage:row.stage};
      });
    });
    const buttons = [button('Move', () => moveMenu(row)), button('Edit', () => edit(row)),
      button('Links', () => destinations(row)), button('Add child', () => add(id)), hide];
    if (row.kind === 'objective' && row.local) {
      buttons.push(button(closed(row) ? 'Reopen objective' : 'Settle objective', () => toggle(row)));
    }
    dialog.replaceChildren(node('h3', row.title), bar(...buttons, button('Cancel', () => dialog.close())));
    dialog.showModal();
  }
  function toggle(row) {
    save(state => {
      state.personal.find(item => item.id === row.id).stage = closed(row) ? 'open' : 'closed';
    });
  }
  function fold(ids) {
    if (editing) save(state => { state.folded = ids; }, null, 'view');
    else { layout.folded = ids; draw(); }
  }
  const search = field('Search work');
  search.type = 'search';
  const view = select('Show', [['Active','Active'],['All','All stages'],['Closed','Closed'],
    ['Hidden','Hidden'],['Ideas','Personal ideas']], filter);
  const list = node('div', '', 'wo-list');
  const tools = bar(search, view, button('Collapse all', () => fold([...groups.keys()])),
    button('Expand all', () => fold([])));
  const revert = button('Undo', () => {
    if (undo) save(state => Object.assign(state, undo), null, 'undo');
  });
  if (editing) tools.append(button('+ Add', () => add()), revert);
  view.onchange = () => {
    filter = view.value;
    if (editing) save(state => {state.filter = filter;}, null, 'view');
    else draw();
  };
  search.oninput = () => { query = search.value.toLowerCase().trim(); draw(); };

  function matches(row) {
    if (filter === 'Hidden' ? !hidden(row.id) : hidden(row.id)) return false;
    if (filter === 'Active' && closed(row) || filter === 'Closed' && !closed(row)) return false;
    if (filter === 'Ideas' && !(row.local && row.kind === 'idea')) return false;
    return !query || [row.title,row.sourceTitle,row.note,row.commission,row.stage,row.id]
      .some(s => s && s.toLowerCase().includes(query));
  }
  function line(row, depth, branch) {
    const {id} = row, folded = layout.folded.includes(id);
    const el = node('div', '', 'wo-line');
    el.dataset.wo = id;
    el.style.setProperty('--depth', Math.min(5, depth));
    if (branch) {
      const twist = button(folded ? '▸' : '▾', () => {
        fold(folded ? layout.folded.filter(x => x !== id) : [...layout.folded, id]);
      }, (folded ? 'Expand ' : 'Collapse ') + row.title);
      twist.setAttribute('aria-expanded', String(!folded));
      el.append(twist);
    }
    if (row.local && row.kind === 'task') {
      const check = node('input');
      check.type = 'checkbox';
      check.checked = closed(row);
      check.disabled = !editing;
      check.setAttribute('aria-label', 'Complete ' + row.title);
      check.onchange = () => toggle(row);
      el.append(check);
    }
    const main = node('div', '', 'wo-main');
    const title = button(row.title, () => open(id));
    title.className = 'wo-title';
    const meta = [row.group ? 'Display group' : row.local ? 'Local ' + row.kind : row.commission,
      row.group ? '' : row.stage, row.cycle && 'Dependency cycle', row.restored && 'Restored'].filter(Boolean);
    main.append(title, node('small', meta.join(' · ')));
    if (row.note) main.append(node('div', row.note, 'wo-note'));
    if (safe(row.issue)) {
      const link = node('a', 'Open issue');
      link.href = row.issue;
      link.rel = 'noopener noreferrer';
      link.target = '_blank';
      main.append(link);
    }
    el.append(main);
    if (editing) el.append(handle(row), button('•••', () => menu(row), 'Options for ' + row.title));
    list.append(el);
  }
  function draw() {
    cancel();
    revert.disabled = !undo;
    list.replaceChildren();
    const flat = query || !['Active','All'].includes(filter);
    function walk(parent, depth) {
      for (const id of siblings(parent)) {
        const row = rows.get(id), visible = matches(row);
        if (visible) line(row, depth, !flat && siblings(id).length);
        if (flat || !visible || !layout.folded.includes(id)) walk(id, depth + (visible && !flat ? 1 : 0));
      }
    }
    walk('', 0);
    if (!list.children.length) list.append(node('p', 'No matching work.'));
  }
  function locate(id) {
    const row = [...list.children].find(el => el.dataset.wo === id);
    row?.scrollIntoView({block:'nearest'});
    row?.querySelector('.wo-grip, .wo-title')?.focus();
  }
  function focus(id) {
    if (!rows.has(id)) return;
    search.value = query = '';
    view.value = filter = hidden(id) ? 'Hidden' : 'All';
    for (let p = rows.get(id).parent; p; p = rows.get(p).parent) {
      layout.folded = layout.folded.filter(x => x !== p);
    }
    draw();
    locate(id);
  }

  root.classList.add('work-outline');
  root.replaceChildren(tools, notice, list, dialog);
  if (reconcile(layout) && editing && !root.hidden) save(() => {}, null, 'automatic');
  rebuild();
  if (!root.hidden) draw();
  return {items: () => [...rows.values()], hidden, focus};
};
