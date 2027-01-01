// Synthetic CE-594 authority for isolated tests only. Never included in a site build.
function ownerFixture() {
  const day = 86400000, start = Date.now();
  let now = start, invalidate, authorized = true, fail = false;
  const items = new Map(), receipts = new Map(), answers = new Map();
  const openings = new Map([['a','first'],['b','second']]);
  function seed(id,workId,role,group) {
    items.set(id,{id,workId,work:'Synthetic '+workId,opening:openings.get(workId),version:1,
      role,group,question:'Should we retain synthetic option '+id+'?',consequence:'The review depends on the choice.',
      state:'open',rationale:'Two approaches passed.',alternatives:['Use another approach.'],
      options:[{id:'yes',label:'Retain'}],actions:['answer','partial','clarify','correct','defer'],
      evidenceUntil:start+day,until:Infinity});
  }
  seed('one','a','Codex','Blocking progress');
  seed('two','a','Claude','Blocking progress');
  seed('three','b','Claude','Blocking progress');
  seed('four','b','Codex',null);
  function sweep() {
    for (const [id,x] of items) {
      if (now >= x.evidenceUntil || now >= x.until || openings.get(x.workId)!==x.opening) {
        for (const [key,r] of receipts) if (r.id===id) receipts.delete(key);
        delete x.alternatives;
        delete x.rationale;
      }
      if (now >= x.until || openings.get(x.workId)!==x.opening) {
        answers.delete(id);
        items.delete(id);
      }
    }
  }
  return {
    onInvalidate(fn) { invalidate=fn; return ()=>{invalidate=null;}; },
    questions() {
      sweep();
      return authorized ? {authorized,validUntil:Date.now()+60000,items:structuredClone([...items.values()])} : {authorized};
    },
    question_act(body) {
      sweep();
      const x=items.get(body.id);
      if (!authorized || !x || x.opening!==body.opening || !x.actions.includes(body.kind)) throw Error();
      const r=receipts.get(body.request);
      if (r) {
        if (r.payload!==JSON.stringify(body)) throw Error();
        return r.result;
      }
      if (x.version!==body.version) return {conflict:true};
      x.version++;
      x.state=body.kind;
      if (body.kind!=='defer') {
        x.until=Math.min(x.until,now+7*day);
        answers.set(body.id,body.text||body.option);
      }
      const result={result:'Recorded '+body.kind};
      receipts.set(body.request,{id:x.id,payload:JSON.stringify(body),result});
      if (fail) {fail=false; throw Error();}
      return result;
    },
    retrieve(id,role) {sweep();return items.get(id)?.role===role && answers.get(id);},
    authorize(value) {authorized=value;invalidate();},
    stop(id) {openings.delete(id);sweep();invalidate();},
    reopen(id) {openings.set(id,'new');sweep();invalidate();},
    race(id) {items.get(id).version++;},
    loseReceipt() {fail=true;},
    advance(days) {now+=days*day;sweep();invalidate();},
    backup() {return structuredClone({items,answers,receipts});},
    restore(data) {
      for (const [dest,src] of [[items,data.items],[answers,data.answers],[receipts,data.receipts]]) {
        dest.clear();
        for (const [k,v] of src) dest.set(k,v);
      }
      sweep();
      invalidate();
    },
    size() {return [items.size,answers.size,receipts.size];}
  };
}
