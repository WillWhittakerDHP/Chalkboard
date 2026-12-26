"""Shared work, from the definition: the state is the list of present uses. Each group with a use is done once and charged
once. A group whose uses do not agree on their terms has no settlement. Written apart from the package, in another
language, and never by keeping anything between operations but the uses themselves."""


def make(initial, limits):
    return {u[0]: tuple(u) for u in initial}


def apply(uses, op):
    if op[0] == "add":
        return {**uses, op[1]: tuple(op[1:])}
    return {i: u for i, u in uses.items() if i != op[1]}


def observe(uses, query):
    groups = {}
    for u in uses.values():
        groups.setdefault(u[1], []).append(u)
    bad = [g for g, us in groups.items() if len({(m, f) for _, _, m, f, _ in us}) > 1]
    if bad:
        return {"kind": "exclusion", "value": "no settlement"}
    v = {"minutes": sum(us[0][2] for us in groups.values()), "fee": sum(us[0][3] for us in groups.values())}
    if query == "settled":
        v["owners"] = sorted([g, min((u for u in us if u[4] == max(x[4] for x in us)), key=lambda u: u[0])[0]] for g, us in groups.items())
    return {"kind": "determination", "value": v}


def lawful(name, uses, op):
    group = [u for u in uses.values() if op[0] == "add" and u[1] == op[2] and u[0] != op[1]]
    agree = all(u[2:4] == tuple(op[3:5]) for u in group)
    if name == "agreeing":
        return agree
    if name == "exact":                    # a removal names a present use, an addition a new one, and terms agree
        return agree and (op[1] in uses) == (op[0] == "remove")
    raise ValueError(name)
