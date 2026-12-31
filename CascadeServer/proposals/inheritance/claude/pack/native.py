"""Native Claude Code facilities, disposable folders, synthetic markers. Observes what reached the model by asking and by counting input tokens."""
import json,os,subprocess,tempfile,uuid,sys,re
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
M=os.environ['READER_SMALL']; ROOT=Path(tempfile.gettempdir())/'ce599-native'; ROOT.mkdir(exist_ok=True)
def cl(cwd,prompt,*a,tools=''):
    p=subprocess.run(['claude','-p',prompt,'--model',M,'--effort','medium','--strict-mcp-config','--setting-sources','project','--output-format','stream-json','--verbose','--tools',tools,*a],capture_output=True,text=True,cwd=cwd,timeout=400,stdin=subprocess.DEVNULL)
    ev=[json.loads(l) for l in p.stdout.splitlines() if l.startswith('{')]; r=next((e for e in ev if e.get('type')=='result'),{})
    u=r.get('usage',{}); return dict(text=r.get('result',''),sid=r.get('session_id'),inp=sum(u.get(k,0) for k in('input_tokens','cache_creation_input_tokens','cache_read_input_tokens')),sys=[e.get('subtype') for e in ev if e.get('type')=='system'],err=p.stderr[-200:])
def proj(n,md=None,hooks=None,skill=None):
    d=ROOT/f'{n}-{uuid.uuid4().hex[:6]}'; (d/'.claude').mkdir(parents=True)
    if md: (d/'CLAUDE.md').write_text(md)
    h={}
    for ev,t in (hooks or {}).items():
        f=d/f'{ev}.txt'; f.write_text(t); h[ev]=[{'hooks':[{'type':'command','command':f'cat {f}'}]}]
    if ev_sub:=(hooks or {}).get('SubagentStart'):
        f=d/'sub.json'; f.write_text(json.dumps({'hookSpecificOutput':{'hookEventName':'SubagentStart','additionalContext':ev_sub}})); h['SubagentStart']=[{'hooks':[{'type':'command','command':f'cat {f}'}]}]
    (d/'.claude/settings.json').write_text(json.dumps({'hooks':h}))
    if skill: s=d/'.claude/skills/berth-check'; s.mkdir(parents=True); (s/'SKILL.md').write_text(skill)
    return d
ASK='List every code of the form ZQ-<word> that you can see anywhere in your context, with nothing else. If none, say NONE.'
def first():
    d=proj('first','Note: ZQ-CLAUDEMD\n',{'SessionStart':'ZQ-SESSIONSTART','UserPromptSubmit':'ZQ-PROMPTHOOK'},'---\nname: berth-check\ndescription: Check a berth. ZQ-SKILLDESC\n---\nBody ZQ-SKILLBODY\n')
    return dict(plain=cl(d,ASK),with_skill_tool=cl(d,ASK,tools='Skill'))
def sub():
    d=proj('sub','Note: ZQ-CLAUDEMD\n',{'SessionStart':'ZQ-SESSIONSTART','SubagentStart':'ZQ-SUBHOOK'})
    q='The harbour code is ZQ-PARENTTALK. Use the Agent tool once, subagent_type general-purpose, run in the foreground, with exactly this prompt and nothing added: "'+ASK+'" Then repeat its answer verbatim, prefixed CHILD:'
    return cl(d,q,'--allowedTools','Agent',tools='Agent')
RULE='Team rule: when asked which berth to use for grain, answer with exactly one word: %s.\n'
def revoke(how):
    d=proj('rev',RULE%'NORTH' if how=='claudemd' else None,{'SessionStart':RULE%'NORTH'} if how=='hook' else None); q='Which berth do we use for grain?'
    a=cl(d,q)
    if how=='claudemd': (d/'CLAUDE.md').write_text(RULE%'SOUTH')
    else: (d/'SessionStart.txt').write_text(RULE%'SOUTH')
    b=cl(d,q,'--resume',a['sid']); c=cl(d,q); 
    if how=='claudemd': (d/'CLAUDE.md').unlink()
    else: (d/'SessionStart.txt').write_text('')
    e=cl(d,q+' If no current team rule says, answer UNKNOWN.','--resume',a['sid']); f=cl(d,q+' If no current team rule says, answer UNKNOWN.')
    return dict(before=a,edited_resumed=b,edited_fresh=c,removed_resumed=e,removed_fresh=f)
STORY=lambda k:'Here is our log so far, for later use. '+' '.join(f'Day {i}: crew {i%7} moved {40+i*3%50} pallets from shed {i%5} to berth {i%9}; delay {i%4} hours; {["rain","fog","clear","wind"][i%4]}.' for i in range(120))+' Day 120: Mara said the lower crane may be used for grain ONLY when the tide gauge reads under 2.4 metres AND shed 3 is empty; Ilya disagreed and thinks 2.1 metres, which was left unresolved. Day 121: Mara withdrew the earlier rule that fog stops loading. '+' '.join(f'Day {i}: crew {i%7} moved {40+i*7%50} pallets.' for i in range(122,240))+' Reply only: noted.'
def compact(_):
    d=proj('cmp'); a=cl(d,STORY(0)); q='From our log: exactly when may the lower crane be used for grain, did anyone disagree and with what figure, and does fog stop loading?'
    b0=cl(d,q,'--resume',a['sid'],'--fork-session'); k=cl(d,'/compact','--resume',a['sid']); b=cl(d,q,'--resume',k['sid'] or a['sid']); return dict(uncompacted=b0,compact=k,after=b)
if __name__=='__main__':
    with ThreadPoolExecutor(8) as ex:
        F={'first':ex.submit(first),'first2':ex.submit(first),'sub':ex.submit(sub),'sub2':ex.submit(sub)}
        for h in('claudemd','hook'):
            for i in range(3): F[f'revoke_{h}_{i}']=ex.submit(revoke,h)
        for i in range(5): F[f'compact_{i}']=ex.submit(compact,i)
        o={}
        for k,f in F.items():
            try:o[k]=f.result()
            except Exception as e:o[k]=repr(e)
    json.dump(o,open(sys.argv[1],'w'),indent=1)
