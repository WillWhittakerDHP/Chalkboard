'use strict';
const $ = id=>document.getElementById(id);
const say = text=>$('message').textContent=text;
let proof;
async function load(){
  const r=await fetch('/settings',{cache:'no-store'});
  if(!r.ok) throw Error();
  const state=await r.json();
  proof=state.csrf;

  $('register').hidden=state.registered;
  $('signin').hidden=!state.registered || !!proof;
  $('billing').hidden=!proof;
  if(!state.registered) say('Step 1 · Connect your dedicated GitHub registration.');
  else if(!proof) say('Only the Cascade owner can manage billing.');
  else say('GitHub connected. Paid sends '+(state.enabled?'enabled':'off')+'. Reserved or used so far: '+state.used+'¢.');
}
async function act(path, data, next){
  const r=await fetch(path,{method:'POST',headers:{'Content-Type':'application/json','X-CSRF':proof||''},body:JSON.stringify(data)});
  if(!r.ok) throw Error();
  location.replace(next || (await r.json()).url);
}
function failed(){say('Setup did not complete. Check the values or reload to sign in again.')}
function take(id){const value=$(id).value.trim();$(id).value='';return value}
$('connect').onclick=()=>act('/register',{client:$('client').value.trim(),secret:take('secret')}).catch(failed);
$('activate').onclick=()=>{
  if(!$('grant').checked || !$('limit').selectedIndex){say('Choose a cap and confirm approval first.');return}
  act('/configure',{limit:Number($('limit').value),key:take('key')},'https://cascadelab.dev/').catch(failed);
};
$('disable').onclick=()=>act('/configure',{limit:0},'/setup').catch(failed);
window.onpageshow=()=>load().catch(failed);
window.onpagehide=()=>{take('secret');take('key');$('billing').hidden=true};
