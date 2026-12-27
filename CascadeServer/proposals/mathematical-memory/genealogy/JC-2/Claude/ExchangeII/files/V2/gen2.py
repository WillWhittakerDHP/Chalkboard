import csv,re
cfg={'B3':('import Comparison\nimport New\n',['Premises','Adapters','Comparison']),'B4':('import CompareB\n',['Shared','Settling','Disturbing','Compare','CompareB']),'B5':('import B5Compare\n',['B5Shared','B5Rounds','B5Acting','B5Cube','B5Compare'])}
for b,(imp,mods) in cfg.items():
    rows=list(csv.reader(open(f'../../fixed/{b}/LEDGER.tsv'),delimiter='\t'))[1:]
    ns=[]
    for r in rows:
        m=re.search(r'B[345]\.[A-Za-z_0-9.\']+',r[2])
        if m and m.group(0) not in('B5.run','B5.Shared'): ns.append(m.group(0).rstrip('.'))
    s=imp+'import Lean\nopen Lean Meta\npartial def go (env : Environment) (n : Name) (s : NameSet) : NameSet := Id.run do\n  if s.contains n then return s\n  let some m := env.getModuleIdxFor? n | return s\n  unless [%s].contains env.header.moduleNames[m]! do return s\n  let mut s := s.insert n\n  let some c := env.find? n | return s\n  for k in c.getUsedConstantsAsSet do s := go env k s\n  return s\nrun_meta do\n  let env ← getEnv\n  for n in [%s] do\n    let s := go env n {}\n    let l := s.toList.filter fun k => k != n && !k.isInternal && !(match env.find? k with | some (.thmInfo _) => false | _ => true)\n    let some c := env.find? n | logInfo m!"missing {n}"\n    let d := c.getUsedConstantsAsSet\n    logInfo m!"@@{n}: DIRECT {l.filter d.contains} | DEEP {l.filter (!d.contains ·)}"\n'%(', '.join('`'+m for m in mods),', '.join('`'+x for x in ns))
    open(f'Reach{b}.lean','w').write(s); print(b,len(ns))
