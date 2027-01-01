// Every release exercises both signed-out entry points, without a chat service.
const {JSDOM} = require('jsdom');
const fs = require('node:fs');
const assert = require('node:assert/strict');
const read = file => fs.readFileSync(process.argv[2]+'/'+file,'utf8');
async function check(home) {
  const doc = read(home?'index.html':'work/index.html');
  const dom = new JSDOM(doc,{url:'https://cascadelab.dev/'+(home?'':'work/'),runScripts:'outside-only'});
  const {window:w}=dom;
  const calls=[];
  w.fetch=async (path,options)=>{
    calls.push([path,options.credentials]);
    return {ok:true,json:async()=>({sources:[{id:'registry'}],events:[],editing:true,
      items:[{id:'a',title:'Sample request',stage:'open',source:'registry',owner:true}]})};
  };
  for (const file of ['outline.js','questions.js','work.js']) {
    assert(doc.includes('"'+file+'"')||doc.includes('"/work/'+file+'"'));
    w.eval(read('work/'+file));
  }
  await new Promise(resolve=>setImmediate(resolve));
  assert.deepEqual(calls,[['/work/feed.json','omit']]);
  assert(w.document.querySelector('#catchup').textContent.includes('Needs Will · 1'));
  assert(w.document.querySelector('#catchup').textContent.includes('Questions for Will'));
  assert(w.document.querySelector('#outline').textContent.includes('+ Add'));
  if (home) {
    assert(!w.document.querySelector('#work-entry').hidden);
    assert(w.document.querySelector('#work-entry>a[href="/work/"]'));
  }
  dom.window.close();
}
check(false).then(()=>check(true)).catch(error=>{console.error(error);process.exitCode=1;});
