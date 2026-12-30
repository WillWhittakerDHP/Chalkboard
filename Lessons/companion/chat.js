'use strict';
const el = id => document.getElementById(id);
const main = document.querySelector('main'), log = document.querySelector('section');
const draft = document.querySelector('textarea'), dialog = document.querySelector('dialog');
const mount = location.hash.slice(1);
const signal = action => parent.postMessage({mount, action},'https://cascadelab.dev');
const channel = new BroadcastChannel('cascade-talk');
let csrf, expiry, timer, current, uncertain, historyPairs = [], generation = crypto.randomUUID();
let open = false, scroll = 0, follow = true, checking = 0;
const say = s => el('notice').textContent = s;
function layout(active) {
  if(open) scroll = log.scrollTop;
  open = active;
  log.hidden = !active;
  el('latest').hidden = !active || follow;
  el('resume').hidden = active || !log.childElementCount;
  signal(active ? 'expand' : 'compact');
  if(active) requestAnimationFrame(()=> log.scrollTop = follow ? log.scrollHeight : scroll);
}
window.addEventListener('message', e=>{
  if(e.source===parent && e.origin==='https://cascadelab.dev' &&
     e.data?.mount===mount && e.data.action==='collapse' && Object.keys(e.data).length===2) {
    layout(false);
    el('resume').focus();
  }
});
function bottom(){
  if(follow) log.scrollTop=log.scrollHeight;
  else el('latest').hidden=!open;
}
log.onscroll=()=>{
  if(!open) return;
  follow=log.scrollHeight-log.scrollTop-log.clientHeight<24;
  el('latest').hidden=follow;
};
el('latest').onclick=()=>{follow=true;bottom()};
el('resume').onclick=()=>layout(true);
el('details').onclick=()=>dialog.showModal();
el('close').onclick=()=>dialog.close();
function append(role, text){
  const article=document.createElement('article'), p=document.createElement('p');
  article.className=role;
  article.setAttribute('aria-label',role==='user'?'You':'Companion');
  p.textContent=text;
  article.append(p);
  for(const name of ['Copy','Quote']){
    const b=document.createElement('button');
    b.textContent=name;
    b.onmousedown=e=>e.preventDefault();
    b.onclick=async()=>{
      const s=getSelection();
      const part=s && p.contains(s.anchorNode) && p.contains(s.focusNode) && s.toString() || text;
      if(name==='Quote'){
        draft.value+='['+(role==='user'?'My':'Companion')+' excerpt, editable] '+part.slice(0,1200)+'\n';
        draft.focus();
      }else{
        try{ await navigator.clipboard.writeText(part);say('Copied') }
        catch{say('Select the passage and use Copy on your device.')}
      }
    };
    article.append(b);
  }
  log.append(article);
  bottom();
}
async function post(path, data, signal){
  const r=await fetch('/'+path,{method:'POST',headers:{'Content-Type':'application/json','X-CSRF':csrf},
    body:JSON.stringify(data),signal});
  if(r.status===401) wipe();
  if(!r.ok) throw r.status;
  return r.json();
}
function end(){
  if(!current) return;
  const t=current;
  current=null;
  t.controller.abort();
  el('send').textContent='Send';
  post('stop', t.ref).catch(()=>{});
  uncertain=t.ref;
  el('check').hidden=false;
  say('Stopped here. The request may still incur charges.');
}
function reset(){
  end();
  el('name').value='';el('address').replaceChildren();
  generation=crypto.randomUUID();
  historyPairs=[];
  uncertain=null;
  el('check').hidden=true;
  draft.value='';
  log.replaceChildren();
  say('');
  layout(false);
}
function wipe(){
  checking++;
  clearTimeout(timer);
  reset();
  el('inventory').replaceChildren();
  el('cost').textContent=el('invite').textContent='';
  csrf=null;
  dialog.close();
  main.hidden=true;
  el('entry').hidden=false;
  el('entry').textContent='Session ended. Reload Cascade to sign in.';
  signal('entry');
}
channel.onmessage=()=>wipe();
el('exit').onclick=async()=>{
  end();
  try{await post('logout',{});channel.postMessage('logout');wipe()}
  catch{say('Sign-out unconfirmed. Try again.')}
};
el('fresh').onclick=()=>{
  if(!dirty()||confirm('Clear this tab, including the draft? Pending work may still cost money.')){
    reset();draft.focus();
  }
};
function dirty(){return draft.value || log.childElementCount}
window.onbeforeunload=e=>{if(dirty()){e.preventDefault();e.returnValue=true}};
el('check').onclick=async()=>{
  const ref=uncertain;
  try{
    const r=await post('status',ref);
    if(uncertain===ref) say('Delivery: '+r.state+'. Lost replies cannot be retrieved. A new request can cost more.');
  }catch{if(uncertain===ref)say('Status unavailable. No automatic retry.')}
};
async function send(){
  if(current){end();return}
  if(!draft.value.trim() || !csrf || Date.now()>=expiry) return;
  if(uncertain&&!confirm('Previous delivery may have cost money. Send a new paid request?'))return;
  const user={role:'user',content:draft.value};
  const messages=[...historyPairs.slice(-7).flat(),user];
  while(new TextEncoder().encode(JSON.stringify(messages)).length>28500){
    if(messages.length===1){say('Please shorten the message. Nothing sent.');return}
    messages.splice(0,2);
  }
  const ref={generation,id:crypto.randomUUID()};
  const t=current={ref,controller:new AbortController()};
  el('check').hidden=true;
  uncertain=null;
  layout(true);follow=true;
  append('user',user.content);
  draft.value='';
  el('send').textContent='Stop';
  say('Thinking…');
  const deadline=setTimeout(()=>t.controller.abort(),75000);
  try{
    const r=await post('send',{...ref,messages},t.controller.signal);
    if(t!==current)return;
    if(!r.answer)throw Error();
    append('assistant',r.answer);
    if(r.state==='complete'){
      historyPairs.push([user,{role:'assistant',content:r.answer}]);
      historyPairs=historyPairs.slice(-7);
      say('Reply ready');
    }else say('Incomplete reply. This exchange will be omitted from later requests.');
  }catch(status){
    if(current!==t)return;
    if([400,402,429].includes(status)){
      if(!draft.value)draft.value=user.content;
      say(status===402?'Allowance reached. Nothing sent.':status===429?'Busy. Try again shortly. Nothing sent.':'Check message size. Nothing sent.');
    }else{
      uncertain=ref;
      el('check').hidden=false;
      say('Delivery uncertain. May incur charges. No automatic retry.');
    }
  }finally{
    clearTimeout(deadline);
    if(current===t){current=null;el('send').textContent='Send'}
  }
}
el('send').onclick=send;
draft.onkeydown=e=>{
  if(e.key==='Enter'&&(e.ctrlKey||e.metaKey)&&!e.isComposing&&!current){e.preventDefault();send()}
};
async function session(){
  const version=++checking;
  main.hidden=true;dialog.close();
  try{
    const s=await (await fetch('/session',{cache:'no-store'})).json();
    if(version!==checking || document.hidden)return;
    if(csrf&&csrf!==s.csrf){wipe();return}
    if(!s.csrf){
      if(!s.login) el("entry").textContent="Companion · Conversation unavailable";
      if(s.login){
        const a=document.createElement('a');
        a.href='/login';a.target='_top';a.textContent='Sign in to talk';
        el('entry').replaceChildren(a);
      }
      signal('entry');return;
    }
    el('atlas').hidden=!s.atlas;
    csrf=s.csrf;
    expiry=Date.now()+s.ttl*1000;
    clearTimeout(timer);timer=setTimeout(wipe,s.ttl*1000);
    el('cost').textContent='Pilot allowance '+s.limit+'¢ total. Up to 4¢ reserved per send. Stopping cannot guarantee cancellation or a refund.';
    el('invite').textContent=s.invitation;
    el('inventory').replaceChildren();
    for(const [id,description] of Object.entries(s.inventory)){
      const p=document.createElement('p');p.textContent=id+' · '+description;el('inventory').append(p);
    }
    el('entry').hidden=true;
    main.hidden=false;
    if(!open || !log.childElementCount) layout(false);
    else signal('expand');
  }catch{
    el('entry').hidden=false;
    el('entry').textContent='Connection unavailable. ';
    const b=document.createElement('button');b.textContent='Reconnect';b.onclick=session;
    el('entry').append(b);signal('entry');
  }
}
function mask(){checking++;main.hidden=true;dialog.close()}
window.onpagehide=mask;
window.onpageshow=session;
document.onvisibilitychange=()=>document.hidden?mask():session();
el('find').onclick=async()=>{
  const gen=generation, name=el('name').value.trim(), kind=el('kind').value;
  const target=el('address');
  target.textContent='Checking the published edition…';
  el('find').disabled=true;
  try{
    const r=await post('point',{name,kind});
    if(gen!==generation)return;
    const a=document.createElement('a');
    a.href=r.url;a.target='_blank';a.rel='noopener noreferrer';
    a.textContent=name+' · '+r.edition+' · view '+r.view;
    target.replaceChildren(a);
  }catch{
    if(gen===generation)target.textContent='No verified address. Check the name or try again after ten seconds.';
  }finally{el('find').disabled=false}
};
