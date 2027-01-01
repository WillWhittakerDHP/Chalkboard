// Provisional CE-594 Owner UI adapter. No production transport or enrollment.
// The Owner facility owns identity, eligibility, deadlines, answers and retries.
// Only an already authenticated Owner mount may bind an interface.
(() => {
  'use strict';
  let owner = null, generation = 0, timer, unsubscribe;
  const panel = document.createElement('dialog');
  panel.id = 'will-questions';
  panel.ariaLabel = 'Questions for Will';
  document.body.append(panel);
  const add = (root, tag, value) => {
    const node = document.createElement(tag);
    if (value) node.textContent = value;
    root.append(node);
    return node;
  };
  function action(root, label, fn) {
    const button = add(root,'button',label);
    button.type='button';
    button.onclick=fn;
    return button;
  }
  function clear() {
    generation++;
    clearTimeout(timer);
    panel.replaceChildren();
  }
  function dismiss() {
    clear();
    panel.close();
  }
  panel.addEventListener('cancel',dismiss);
  window.addEventListener('pagehide',dismiss);
  document.addEventListener('visibilitychange',()=>{
    if (document.hidden) dismiss();
  });
  function header() {
    clear();
    action(panel,'Close',dismiss);
    add(panel,'h2','Questions for Will');
  }
  function unavailable() {
    header();
    add(panel,'p','The protected Owner view is unavailable. Question status is unknown.');
  }
  function fair(items) {
    const groups = new Map();
    for (const item of items) {
      if (!groups.has(item.work)) groups.set(item.work,[]);
      groups.get(item.work).push(item);
    }
    const result=[];
    while (groups.size) for (const [id,q] of groups) {
      result.push(q.shift());
      if (!q.length) groups.delete(id);
    }
    return result;
  }
  function card(item, ticket) {
    const box=add(panel,'article');
    add(box,'small',[item.work,item.role,item.state].join(' · '));
    add(box,'p',item.question);
    add(box,'p',item.consequence);
    const detail=add(box,'details');
    add(detail,'summary','Context and options');
    add(detail,'p',item.rationale);
    for (const line of item.alternatives||[]) add(detail,'p',line);
    if (item.investigator && owner.openInvestigator)
      action(detail,'Open investigator',()=>owner.openInvestigator(item));
    const text=add(box,'textarea');
    text.autocomplete='off';
    text.spellcheck=false;
    text.ariaLabel='Your response';
    text.placeholder='Answer in your own words';
    const labels={answer:'Answer',partial:'Partial answer',clarify:'Ask for clarification',
      correct:'Correct',defer:'Defer',dismiss:'Dismiss'};
    let pending;
    async function send(kind, option) {
      if (ticket!==generation || !item.actions.includes(kind)) return;
      if (!option && !['defer','dismiss'].includes(kind) && !text.value.trim()) {
        text.focus();
        return;
      }
      const body={id:item.id,opening:item.opening,version:item.version,kind,
        option:option?.id,text:option?'':text.value.trim()};
      const same=pending && JSON.stringify(pending.body)===JSON.stringify(body);
      if (!same) pending={body,request:crypto.randomUUID()};
      box.inert=true;
      try {
        const response=await owner.question_act({...body,request:pending.request});
        if (ticket!==generation) return;
        await show(null,response.conflict?'The question changed. Review it again before submitting.':response.result);
      } catch {
        if (ticket!==generation) return;
        box.inert=false;
        notice.textContent='Result unknown. Retry the same response or refresh before changing it.';
      }
    }
    if (item.actions.includes('answer')) for (const option of item.options||[])
      action(box,option.label,()=>send('answer',option));
    for (const kind of item.actions) if (Object.hasOwn(labels,kind))
      action(box,labels[kind],()=>send(kind));
    const notice=add(box,'p');
    notice.role='status';
  }
  async function show(work, result) {
    header();
    if (!panel.open) panel.showModal();
    if (!owner) return unavailable();
    const ticket=generation;
    add(panel,'p','Checking Owner access…');
    try {
      const snapshot=await owner.questions();
      if (ticket!==generation) return;
      if (!snapshot.authorized || !Number.isFinite(snapshot.validUntil) || snapshot.validUntil<=Date.now())
        return unavailable();
      header();
      const current=generation;
      // Never keep the view beyond its earliest deadline, even after a failed refresh.
      timer=setTimeout(dismiss,Math.min(snapshot.validUntil-Date.now(),2147483647));
      if (result) add(panel,'p',result).role='status';
      action(panel,'Refresh',()=>show(work));
      if (work) action(panel,'All authorized work',()=>show());
      const rows=snapshot.items.filter(x=>!work || x.workId===work);
      if (!rows.length) add(panel,'p','No current questions in this authorized view.');
      const groups=['Blocking progress','Can proceed without an answer','Worth considering'];
      for (const name of [...groups,'Unclassified']) {
        const subset=rows.filter(x=>(groups.includes(x.group)?x.group:'Unclassified')===name);
        if (!subset.length) continue;
        add(panel,'h3',name);
        for (const item of fair(subset)) card(item,current);
      }
    } catch {if (panel.open && (ticket===generation || ticket+1===generation)) unavailable();}
  }
  window.WorkQuestions={
    open:work=>show(work),
    bind(adapter) {
      dismiss();
      unsubscribe?.();
      owner=adapter;
      unsubscribe=owner?.onInvalidate(dismiss);
    }
  };
})();
