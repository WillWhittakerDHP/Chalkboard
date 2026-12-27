"""For each original sample theorem: which edition theorem has the identical statement, and does it rest on originals? usage: audit.py EDITION MODULES..."""
import sys,subprocess,os,re
S='/tmp/claude-0/s/285422884652/scratchpad/';b=sys.argv[1];mods=sys.argv[2:]
thm=[l.split()[1] for l in open(S+'build/SAMPLE.txt') if l.startswith('### ') and '(theorem)' in l];home=open(S+'sample-modules.txt').read().split()
q=lambda L:'['+', '.join('`'+x for x in L)+']'
code='import Lean\n'+''.join(f'import {m}\n' for m in dict.fromkeys(mods+home))+'''open Lean
partial def reach (env : Environment) : List Name → NameSet → NameSet
  | [], s => s
  | n :: r, s => if s.contains n then reach env r s else match env.find? n with
    | none => reach env r (s.insert n)
    | some c => reach env (c.type.getUsedConstants.toList ++ ((c.value? (allowOpaque := true)).elim [] (·.getUsedConstants.toList)) ++ r) (s.insert n)
def modOf (env : Environment) (n : Name) : Name := ((env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous
def cas (m : Name) : Bool := [`CascadeMemory, `Cascade, `Inquiry, `Organization, `Form, `Ops, `Prep, `Reduce, `Combined].any (·.isPrefixOf m)
def norm (c : ConstantInfo) : Expr := c.type.instantiateLevelParams c.levelParams ((List.range c.levelParams.length).map fun i => .param (.num `u i))
run_cmd do
  let env ← getEnv
  let S : List Name := '''+q(thm)+'''
  let ed : List Name := '''+q(mods)+'''
  let mine := env.constants.fold (init := #[]) fun a n c => if ed.contains (modOf env n) && !n.isInternalDetail && (c matches .thmInfo _) then a.push (n, norm c) else a
  let mut ok := 0; let mut clean := 0; let mut miss : List Name := []; let mut dirty : List (Name × Nat) := []; let mut bad : List Name := []
  for t in S do
    let some c := env.find? t | continue
    let ty := norm c
    match mine.filter (fun p => p.2 == ty) with
    | #[] => miss := t :: miss
    | ms =>
      ok := ok + 1
      let best := ms.map fun p => let s := reach env [p.1] {}
        let ca := s.toList.filter fun n => cas (modOf env n) && !n.isInternal && ((env.find? n).elim false (· matches .thmInfo _))
        (ca.length, S.any (fun f => s.contains f) || s.contains ``sorryAx)
      let g := best.filter (fun x => !x.2)
      if g.isEmpty then bad := t :: bad
      else if g.any (·.1 == 0) then clean := clean + 1 else dirty := (t, (g.map (·.1)).foldl min 9999) :: dirty
  IO.println s!"'''+b+''': identical statement {ok}/50; rests on no Cascade theorem {clean}; rests on other Cascade theorems {dirty}; rests on a sample theorem {bad}; no identical statement {miss}"
'''
d=S+'chk/'+b;open(d+'/Audit.lean','w').write(code)
r=subprocess.run([S+'bin/leanv','Audit.lean'],cwd=d,env=dict(os.environ,EXTRA=':'.join([d]+[x for x in os.environ.get('MORE','').split(':') if x])),capture_output=True,text=True);print((r.stdout+r.stderr)[-1800:])
