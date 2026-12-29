"""Scratch (JC-3.4, inventory #46 R1): the index rule applied to the instruments themselves.
Units: the functions and methods of the consolidation tools, as written.  A unit refers to another when its body names
it: a function of its own module, `module.function` of an imported tool, or `self.method` of its own class.  The score,
the rows and both computations are dependencies.py's own (`scores`, `route_counts`), so the index code is in its own index.
args: TREE (a checkout) [UNIT ...] (units to say more of, e.g. dependencies.cmd_score)"""
import ast
import collections
import json
import pathlib
import sys

tree = pathlib.Path(sys.argv[1]).resolve()
home = tree / "CascadeMemory" / "consolidation"
sys.path.insert(0, str(home))
import dependencies as D  # noqa: E402

mods = {p.stem: ast.parse(p.read_text(encoding="utf-8")) for p in sorted(home.glob("*.py"))}
units, body, owner = [], {}, {}
for m, t in mods.items():
    for node in t.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            units.append(f"{m}.{node.name}"); body[units[-1]] = node; owner[units[-1]] = (m, None)
        elif isinstance(node, ast.ClassDef):
            for sub in node.body:
                if isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    units.append(f"{m}.{node.name}.{sub.name}"); body[units[-1]] = sub; owner[units[-1]] = (m, node.name)
at = {u: i for i, u in enumerate(units)}
alias = {}
for m, t in mods.items():
    alias[m] = {}
    for node in ast.walk(t):
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name in mods:
                    alias[m][a.asname or a.name] = a.name
        elif isinstance(node, ast.ImportFrom) and node.module in mods:
            for a in node.names:
                alias[m]["from:" + (a.asname or a.name)] = f"{node.module}.{a.name}"
par, unresolved = [set() for _ in units], 0
for u in units:
    m, cls = owner[u]
    for node in ast.walk(body[u]):
        hit = None
        if isinstance(node, ast.Name) and isinstance(node.ctx, ast.Load):
            hit = f"{m}.{node.id}" if f"{m}.{node.id}" in at else alias[m].get("from:" + node.id)
        elif isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            if node.value.id in alias[m]:
                hit = f"{alias[m][node.value.id]}.{node.attr}"
                unresolved += hit not in at
            elif node.value.id == "self" and cls:
                hit = f"{m}.{cls}.{node.attr}"
        if hit in at and at[hit] != at[u]:
            par[at[u]].add(at[hit])
        elif hit in at:
            par[at[u]].add(at[u])                      # a unit that names itself
adj = [sorted(p) for p in par]
strict = [[j for j in p if j != i] for i, p in enumerate(adj)]
S, depth, sets = D.scores(strict)
import families  # noqa: E402
comps = [c for c in families.sccs(len(units), adj) if len(c) > 1 or c[0] in par[c[0]]]
agree = undefined = 0
for i in range(len(units)):
    e, u = D.route_counts(strict, i)
    if u or S[i] is None:
        undefined += 1
        assert bool(u) == (S[i] is None), units[i]
    else:
        agree += sum(e.values()) == S[i]
users = collections.Counter(j for p in strict for j in p)
known = [i for i in range(len(units)) if S[i] is not None]
cmds = sorted(u for u in units if u.split(".")[-1].startswith("cmd_"))
out = {"tree": str(tree.name), "modules": len(mods), "units": len(units), "direct_references": sum(map(len, strict)),
       "references_to_a_tool_name_that_is_no_function": unresolved,
       "score_defined": len(known), "score_undefined": undefined, "both_computations_agree": agree,
       "sets_that_refer_to_each_other": [sorted(units[i] for i in c) for c in sorted(comps, key=len, reverse=True)[:6]],
       "in_such_sets": sum(map(len, comps)),
       "most_rested_on_directly": [[units[j], k] for j, k in users.most_common(8)],
       "largest_scores": [[units[i], S[i], depth[i]] for i in sorted(known, key=lambda i: -S[i])[:8]],
       "commands": len(cmds), "commands_without_a_score": [c for c in cmds if S[at[c]] is None][:12]}
print(json.dumps(out, ensure_ascii=False))
for name in sys.argv[2:]:
    i = at[name]
    e, u = D.route_counts(strict, i)
    need = sorted(((units[j], k) for j, k in e.items()), key=lambda x: (-x[1], x[0]))
    print(json.dumps({"unit": name, "score": S[i], "depth": depth[i], "refers_directly_to": [units[j] for j in strict[i]],
                      "rests_on": len(e), "most_routes_first": need[:10], "undefined_through": [units[j] for j in sorted(u)][:6]},
                     ensure_ascii=False))
