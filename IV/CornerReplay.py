"""Compile the candidate in isolation and compare statement/body supports by direct traversal."""
from pathlib import Path
import sys, tempfile, json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"CascadeMemory/consolidation"))
import existing, finder, incidence, policy, tree

path = 'IV/TightTolerance.lean'
print('candidate',tree.file_sha(Path(path)))
env, paths, foundation, project = finder.lean_setup()
order, entries = existing.closure([path])
exe, tool_key = finder.build_tool(env, foundation)
work = tree.DATA/'inquiry'
work.mkdir(parents=True, exist_ok=True)
with tempfile.TemporaryDirectory(dir=work) as tmp:
    stage=Path(tmp)
    units, failed = existing.elaborated(order, entries, stage, env, paths, project)
    if failed:
        raise SystemExit(str(failed)[-800:])
    finder.read_units(units, env, exe, tool_key, {'lean': foundation['lean'], 'foundation': foundation['build_id'],
          'foundation_kind': foundation['kind'], 'build': None, 'maintained_sources': None},
          dump=stage/'dump', jobs=1, say=lambda m: None)
    mine=incidence.Incidence(of=incidence.records(stage/'dump'))
root=Path('/lab/corpus/current').resolve()
print('edition',root,json.loads((root/'EDITION.json').read_bytes())['revision'])
base=policy.under(root/'incidence',foundation['build_id'])
union=incidence.over(mine,base)
assert union.about['complete'], union.about
ns='Cascade.MinimalFailure.'
def supports(data, targets):
    top,edges,_,_=incidence.project(data)
    ix={u:i for i,u in enumerate(top)}
    def support(n):
        u,=data.at[ns+n]
        todo=[ix[u]]
        seen=set()
        while todo:
            for t,b in edges[todo.pop()].items():
                if b & (1|2|8|16) and t not in seen:
                    todo.append(t)
                    seen.add(t)
        return sorted(data.name[top[i]] for i in seen)
    return {t:set(support(t)) for t in targets}
a,b,c,d='HellyWitness','separated_helly','tol_minFail_card_le','tol_helly_iff_of_minFail_eq'
old=supports(base,[a,b,c])
new=supports(union,[a,b,c,d])
assert all(old[k]==new[k] for k in old)
goal=(old[c]-(old[a]-old[b]))|(old[b]-old[a])
print('old',sorted(old[c]),'predicted',sorted(goal),'actual',sorted(new[d]),'equal',new[d]==goal)
assert new[d]==goal
