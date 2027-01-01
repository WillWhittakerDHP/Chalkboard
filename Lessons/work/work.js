(() => {
  'use strict';
  const root = document.querySelector('#catchup'), home = document.querySelector('#work-entry');
  const el = (parent, tag, text, cls) => {
    const n = document.createElement(tag);
    if (text != null) n.textContent = text;
    if (cls) n.className = cls;
    parent.append(n);
    return n;
  };
  function button(parent, title, action, cls) {
    const n = el(parent, 'button', title, cls);
    n.type = 'button';
    n.onclick = action;
    return n;
  }
  function safe(value) {
    if (typeof value !== 'string' || !/^https:\/\/[a-z0-9.-]+\//i.test(value) ||
        /[\s\\?\u0000-\u001f]|%(?:00|0a|0d|2f|5c|3f|40)/i.test(value)) return false;
    try {
      const u = new URL(value), host = u.hostname;
      if (!host.includes('.') || host.includes('xn--') || host.includes('..') || /[.\d]$/.test(host) ||
          /(?:^|\/)(?:share|invite|auth|login|token|signed)(?:\/|$)/i.test(decodeURIComponent(u.pathname)) ||
          (u.hash && !/^#[a-z0-9_-]+$/i.test(u.hash))) return false;
      if (/chatgpt|claude|openai|anthropic|codex/i.test(host))
        return ['chatgpt.com','chat.openai.com','claude.ai','www.claude.ai','openai.com','platform.openai.com'].includes(host);
      return true;
    } catch { return false; }
  }
  function link(parent, text, url) {
    if (!safe(url)) return;
    const a = el(parent, 'a', text);
    a.href = url;
    a.target = '_blank';
    a.rel = 'noopener noreferrer';
  }
  const date = value => new Date(value).toLocaleString(undefined, {dateStyle:'medium', timeStyle:'short'});
  const day = 86400000;
  const active = x => !x.group && !/^(current|observed|refused|failed|unavailable|closed|stopped|done|landed|resolved|completed|deployed|verified)$/i.test(x.stage);
  const blocked = x => x.blocked || x.stage === 'blocked';
  const quiet = x => active(x) && x.updated && Date.now()-Date.parse(x.updated)>7*day;
  const status = x => [x.stage, x.role, x.assignment, x.updated && date(x.updated), quiet(x) && 'No change observed for a week'].filter(Boolean).join(' · ');
  function plain(s) {
    return typeof s === 'string' && s.length <= 220 && s.trim().split(/\s+/).length <= 30 &&
      !/[\r\n#`\[\]]|https?:|\b[a-f\d]{7,}\b|\b(?:GET|POST|HTTP|MCP|[A-Z]{1,4}-\d+|[1-5]\d\d)\b|\w+\.\w+\/|[.!?]\s/i.test(s) && s.trim();
  }
  function line(x, e) {
    const name = plain(x.title.replace(/^[A-Z]+-\d+\s*[·—:-]?\s*/, '')
      .replace(/^\[toolchain\] /i, '').replace(/\bMCP\b/g,'the tool interface')) || (x.commission ? 'The commission' : 'The work item');
    if (e && e.id === x.id+':opened' && !name.endsWith('?'))
      return 'A new issue opened for '+name.replace(/[.!]$/,'')+'.';
    if (!e && name.endsWith('?') && !x.owner && !blocked(x)) return name;
    const what = e ? (plain(e.summary) || 'has a recorded change') :
      (x.owner ? 'needs Will’s attention' : blocked(x) ? 'is blocked' :
        /review/.test(x.stage) ? 'is waiting for review' : x.restored ? 'has returned to the outline' :
        x.stage === 'unavailable' ? 'has no current status available' : active(x) ? 'remains open' : 'has a recorded outcome');
    return e && plain(e.summary) ? what : name.replace(/[.!?]$/, '') + ' ' + what + '.';
  }
  function render(data) {
    root.replaceChildren();
    const now = Date.now(), key = 'cascade.work.views.1';
    let history = {};
    try { history = JSON.parse(localStorage.getItem(key)) || {}; } catch {}
    const last = history.last || {}, previous = history.previous || {};
    const sources = new Map(data.sources.map(s=>[s.id,s]));
    const stale = s => !s.through || now-Date.parse(s.through)>15*60000;
    const warn = data.sources.filter(s=>s.gap || stale(s));
    const top = el(root,'div','', 'tools');
    const range = el(top,'select');
    range.ariaLabel = 'Time window';
    for (const [k,v] of Object.entries({since:Object.keys(last).length?'Since your last visit':'Recent changes · 14 days',
      previous:'Previous visit',day:'Last 24 hours',week:'Last 7 days',custom:'Custom dates'}))
      range.add(new Option(v,k));
    const pick = el(top,'select');
    pick.ariaLabel = 'Active item';
    const custom = el(root,'div');
    const dates = ['From','Through'].map(label=>{
      const input = el(el(custom,'label',label+' '),'input');
      input.type = 'date';
      input.onchange = draw;
      return input;
    });
    const tabs = el(root,'div',null,'tools');
    const choices = ['Changed','Needs Will','Blocked elsewhere','Resume','Inactive','Who','Objectives','Evidence'];
    let selected = 0, limit = 6;
    const buttons = choices.map((name,i)=>button(tabs,name,()=>{selected=i;limit=6;draw();}));
    buttons[1].after(button(tabs,'Questions for Will',()=>window.WorkQuestions.open()));
    const info = el(root,'details');
    el(info,'summary',warn.length ? 'Coverage incomplete · '+warn.map(s=>s.id).join(', ') : 'Source coverage and freshness',warn.length?'warn':'');
    for (const s of data.sources) el(info,'small',[s.id,s.start && 'From '+date(s.start),s.through && 'Through '+date(s.through),
      s.gap,stale(s) && 'Stale or unavailable',s.note].filter(Boolean).join(' · '));
    el(info,'small','Activity reflects observed records. An open task or a thread link cannot confirm a running session.');
    link(info,'Older issue history','https://github.com/WillWhittakerDHP/Chalkboard/issues');
    const list = el(root,'div');
    const modal = el(root,'dialog');
    let rows, byId;
    const edges = x => [x.parent,...(x.contributes||[]),...(x.related||[]),...(x.depends||[])].filter(Boolean);
    function related(x) {
      return rows.filter(y=>edges(x).includes(y.id)||edges(y).includes(x.id));
    }
    function open(id) {
      const x = byId.get(id);
      if (!x) return;
      modal.replaceChildren();
      button(modal,'Close',()=>modal.close(),'close');
      el(modal,'h2',x.title);
      el(modal,'small',[x.commission, status(x)].filter(Boolean).join(' · '));
      if (x.note) el(modal,'p',x.note);
      for (const [key,val] of [['Last verified',x.checkpoint],['Next',x.next],['Hold',x.hold]])
        if (plain(val)) el(modal,'p',key+' · '+val);
      if (!x.local && !x.group) button(modal,'Questions for Will',()=>window.WorkQuestions.open(x.id));
      const dest = el(modal,'div',null,'tools');
      link(dest,'Open issue',x.issue);
      let thread = false;
      for (const l of [...(x.links||[])].sort((a,b)=>Number(!!a.previous)-Number(!!b.previous) ||
          (a.role||'').localeCompare(b.role||'') || (a.provider||'').localeCompare(b.provider||''))) {
        if (!safe(l.url)) continue;
        const session = l.kind === 'thread' || (!l.kind && l.provider);
        if (session) thread = true;
        el(modal,'small',[l.previous?'Previous session':'',l.role,l.provider,l.label,new URL(l.url).hostname].filter(Boolean).join(' · '));
        link(modal,session?'Open thread':l.kind==='preview'?'Open preview':l.kind==='website'?'Open website':'View evidence',l.url);
      }
      if (!thread) el(modal,'small','No original thread available. Search '+(x.provider || 'your host')+' for '+(x.commission || x.title)+'.');
      else el(modal,'small','Access depends on your existing host login.');
      const connections = related(x);
      if (connections.length) {
        el(modal,'h3','Objectives and related work');
        for (const y of connections) button(modal,y.title,()=>open(y.id),'line');
      }
      const history = data.events.filter(e=>e.item===id).sort((a,b)=>b.at.localeCompare(a.at));
      if (history.length) {
        const more = el(modal,'details');
        el(more,'summary','History · '+history.length);
        for (const e of history) {
          el(more,'small',date(e.at));
          el(more,'p',line(x,e));
          link(more,'View evidence',e.url);
        }
      }
      button(modal,'Filter to this item',()=>{pick.value=id;modal.close();draw();root.scrollIntoView();});
      if (!home) button(modal,'Show in outline',()=>{modal.close();outline.focus(id);});
      el(modal,'h3','Continuation prompt');
      const prompt = el(modal,'textarea');
      prompt.ariaLabel='Editable continuation prompt';
      const source = [x.issue,...(x.links||[]).filter(l=>!l.local && (!l.kind || l.kind==='evidence')).map(l=>l.url)].find(safe);
      const known = [x.commission,x.role].filter(Boolean).join(' · ');
      prompt.value = ['Resume '+(x.sourceTitle || x.title)+(known?' under '+known:'')+'.',
        plain(x.checkpoint) && 'Last verified — '+x.checkpoint, plain(x.next) && 'Next — '+x.next,
        plain(x.hold) && 'Preserve — '+x.hold, 'Keep existing limits and confirm authority before continuing.',
        source && 'Check '+source+' before continuing.'].filter(Boolean).join('\n');
      const gaps = [!plain(x.checkpoint)&&'checkpoint',!plain(x.next)&&'next step',!source&&'source'].filter(Boolean);
      if (gaps.length) el(modal,'small','Unconfirmed · '+gaps.join(', '));
      const copy = button(modal,'Copy continuation',async()=>{
        prompt.select();
        try {await navigator.clipboard.writeText(prompt.value);copy.textContent='Copied';}
        catch {copy.textContent='Select and copy the text above';}
      });
      if (!modal.open) modal.showModal();
      modal.scrollTop=0;
    }
    function within(e) {
      const at = Date.parse(e.at), seen = Date.parse(e.seen||e.at);
      const before = Date.parse(last[e.source]), older = Date.parse(previous[e.source]);
      switch(range.value) {
        case 'since': return isFinite(before) ? seen>before : at>=now-14*day;
        case 'previous': return seen<=before && (isFinite(older)?seen>older:at>=before-14*day);
        case 'day': return at>=now-day;
        case 'week': return at>=now-7*day;
        case 'custom': return (!dates[0].value || at>=Date.parse(dates[0].value+'T00:00')) &&
          (!dates[1].value || at<=Date.parse(dates[1].value+'T23:59:59.999'));
      }
    }
    function draw() {
      custom.hidden = range.value!=='custom';
      list.replaceChildren();
      const x = byId.get(pick.value);
      const inScope = new Set(x ? [x.id] : []);
      if (x?.group || x?.kind === 'objective') {
        // Explicit links and display descendants participate in an objective's view.
        const members = new Map();
        for (const y of rows) for (const parent of [y.parent,...y.contributes]) {
          if (!members.has(parent)) members.set(parent,[]);
          members.get(parent).push(y.id);
        }
        for (const id of inScope) for (const child of members.get(id)||[]) inScope.add(child);
      }
      const facts = rows.filter(y=>!y.group && !y.local && (!x || inScope.has(y.id)));
      const current = facts.filter(active);
      const visible = current.filter(y=>!outline.hidden(y.id));
      const changes = data.events.filter(e=>(!x||inScope.has(e.item))&&byId.has(e.item)&&within(e))
        .sort((a,b)=>b.at.localeCompare(a.at)).map(e=>({row:byId.get(e.item),event:e}));
      const sets = [changes,current.filter(y=>y.owner),current.filter(y=>blocked(y)&&!y.owner),
        visible.sort((a,b)=>Number(!!b.restored)-Number(!!a.restored)||String(b.updated).localeCompare(String(a.updated))),
        visible.filter(quiet),x?[x]:visible,x?related(x):rows.filter(y=>y.group||y.kind==='objective'),
        (x?[x]:facts).filter(y=>safe(y.issue)||y.links?.some(l=>safe(l.url)))];
      buttons.forEach((b,i)=>{
        b.textContent=choices[i]+' · '+sets[i].length;
        b.setAttribute('aria-pressed',String(i===selected));
      });
      const results = sets[selected];
      if (!results.length) el(list,'p','No matching records in the available sources.');
      for (const entry of results.slice(0,limit)) {
        const y = entry.row || entry, e = entry.event;
        const row = button(list,selected>=5 ? y.title : line(y,e),()=>open(y.id),'line');
        el(row,'small',[e && date(e.at),y.commission,(e && !line(y,e).includes(y.title) || !e && line(y,e).startsWith('The work item')) && y.title,
          !e && status(y),selected===5 && !y.role && !y.assignment && 'Assignment unknown',sources.get(y.source)?.gap && 'Source unavailable'].filter(Boolean).join(' · '));
      }
      if (limit<results.length) button(list,'Show more',()=>{limit+=20;draw();});
    }
    function changed() {
      rows = outline.items();
      byId = new Map(rows.map(x=>[x.id,x]));
      const id = pick.value;
      pick.replaceChildren(new Option('All work',''));
      for (const x of rows) pick.add(new Option(x.title,x.id));
      if (byId.has(id)) pick.value=id;
      draw();
    }
    const outline = window.WorkOutline(document.querySelector('#outline'),data.items,{open,changed,safe,editing:data.editing===true});
    pick.onchange=range.onchange=()=>{limit=6;draw();};
    changed();
    if (home) {home.hidden=false;return;}
    function viewed() {
      if (document.visibilityState !== 'visible') return;
      document.removeEventListener('visibilitychange',viewed);
      requestAnimationFrame(()=>{
        if (document.visibilityState!=='visible') return;
        try {
          const current = JSON.parse(localStorage.getItem(key)) || {};
          const next = {...current.last}, prior = {...current.previous};
          for (const s of data.sources) {
            if (s.gap||!Date.parse(s.through)||Date.parse(s.through)<=(Date.parse(next[s.id])||0)) continue;
            prior[s.id]=next[s.id];
            next[s.id]=s.through;
          }
          localStorage.setItem(key,JSON.stringify({last:next,previous:prior}));
        } catch {el(info,'small','This browser cannot save your last visit.');}
      });
    }
    document.addEventListener('visibilitychange',viewed);
    viewed();
  }
  async function load() {
    try {
      const response = await fetch('/work/feed.json',{cache:'no-store',credentials:'omit',redirect:'error'});
      if (!response.ok) throw Error();
      const data = await response.json();
      if (!data.sources.length) throw Error();
      render(data);
    } catch {
      root.textContent='Work records are unavailable. Your last visit has been preserved. ';
      button(root,'Retry',load);
      if (!home) button(root,'Questions for Will',()=>window.WorkQuestions.open());
    }
  }
  // Revalidate after a restored browser visit without shifting an active digest.
  window.addEventListener('pageshow',e=>{if (e.persisted) location.reload();});
  load();
})();
