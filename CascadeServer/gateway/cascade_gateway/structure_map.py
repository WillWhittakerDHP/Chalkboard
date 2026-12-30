"""Offline, disposable Python capability map. Inputs are source files in a trusted
checkout. No importing those files, consulting running services or indexing stores.

The raw map is engineering evidence. Even source positions, hashes, reverse users
and aggregates can disclose changes. Only project an independently authorized set
of units, before computing any caller's statistics. This is a structural model,
not a permission checker, execution trace, sufficient route or effect guarantee.

Edges point from consumer to prerequisite. Ordered part edges preserve the AST,
including separate occurrences. Follow conditions up the enclosing part chain
to the executable scope. Opposite outcomes on one test are alternatives. A
transfer that was not taken is one term, *including* its enclosing conditions,
not a conjunction of their negations. Implicit exceptions, dynamic dispatch and
the number of loop passes are outside the ordinary predecessor model.
"""
from __future__ import annotations

import ast
import hashlib
import json
import sys
from collections import defaultdict
from pathlib import Path

VERSION = f"static-python-v1/{sys.version_info.major}.{sys.version_info.minor}"
_DEFS = (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)
_LOOPS = (ast.For, ast.AsyncFor, ast.While)
_TRANSFERS = (ast.Break, ast.Continue, ast.Return, ast.Raise)
_COMPS = (ast.ListComp, ast.DictComp, ast.SetComp, ast.GeneratorExp)
_SCOPES = (*_DEFS, ast.Lambda, *_COMPS)
_BLOCKS = (*_SCOPES, *_LOOPS)
_ASSIGNMENTS = (ast.Assign, ast.AnnAssign, ast.AugAssign, ast.NamedExpr)
_MARKERS = (ast.operator, ast.cmpop, ast.boolop, ast.unaryop, ast.expr_context)


def _hash(data):
    return hashlib.sha256(data).hexdigest()


def _key(*parts):
    return "u:" + _hash("\0".join(parts).encode())[:32]


def _anchor(node):
    """A named definition has its own identity. Other units use a lexical slot
    relative to that definition. Equal siblings need an occurrence number.
    Changing a constant in place changes content, not its slot.
    """
    if isinstance(node, (ast.arg, ast.keyword)):
        return node.arg or "**"
    if isinstance(node, (ast.Assign, ast.AnnAssign)):
        target = node.targets[0] if isinstance(node, ast.Assign) else node.target
        return "assign:" + ",".join(n.id for n in ast.walk(target) if isinstance(n, ast.Name))
    if isinstance(node, ast.Expr) and isinstance(node.value, ast.Call):
        func = node.value.func
        if isinstance(func, (ast.Name, ast.Attribute)):
            return "call:" + (func.id if isinstance(func, ast.Name) else func.attr)
    return type(node).__name__


def _edge(target, kind, **detail):
    return {"target": target, "kind": kind, **detail}


class _Source:
    def __init__(self, units, root, file):
        self.units = units
        self.module = "py:" + file.stem
        self.source = file.relative_to(root).as_posix()
        if file.resolve() != file:
            raise ValueError("source must be a regular checkout file")
        self.data = file.read_bytes()
        self.lines = [0]
        for line in self.data.splitlines(keepends=True):
            self.lines.append(self.lines[-1] + len(line))
        self.keys = {}
        self.nodes = {}
        self.parents = {}
        self.scopes = {}
        self.bindings = defaultdict(list)
        self.imports = {}
        self.tree = ast.parse(self.data, self.source)
        self.add(self.tree, self.module, self.module)

    def add(self, node, key, scope):
        if key in self.units:
            raise ValueError(f"duplicate unit {key}")
        self.keys[node] = key
        self.nodes[key] = node
        self.scopes[node] = scope
        if isinstance(node, _DEFS):
            self.bindings[scope, node.name].append(key)
        elif isinstance(node, ast.arg):
            self.bindings[scope, node.arg].append(key)
        elif isinstance(node, ast.Name) and isinstance(node.ctx, ast.Store):
            binding = self.parents[node]
            while isinstance(binding, (ast.Tuple, ast.List, ast.Starred)):
                binding = self.parents[binding]
            if isinstance(binding, (ast.For, ast.AsyncFor, ast.comprehension)):
                binding = node
            self.bindings[scope, node.id].append(self.keys[binding])
        elif isinstance(node, ast.alias):
            parent = self.parents[node]
            name = node.asname or node.name.split(".")[0]
            self.bindings[scope, name].append(key)
            if isinstance(parent, ast.ImportFrom) and (parent.level or parent.module == "cascade_gateway"
                                                      or (parent.module or "").startswith("cascade_gateway.")):
                prefix = (parent.module or "").removeprefix("cascade_gateway").strip(".")
                self.imports[key] = "py:" + (prefix + "." if prefix else "") + node.name

        row = self.units[key] = {"source": self.source, "kind": type(node).__name__,
                                 "visibility": "engineering", "provenance": "syntax", "edges": []}
        if isinstance(node, _SCOPES):
            scope = key
        counts = {}
        for field, value in ast.iter_fields(node):
            for child in value if isinstance(value, list) else [value]:
                if isinstance(child, _MARKERS):
                    row.setdefault("operators", []).append(type(child).__name__)
                    continue
                if not isinstance(child, ast.AST):
                    continue
                named = isinstance(child, _DEFS)
                anchor = child.name if named else _anchor(child)
                index = counts[field, anchor] = counts.get((field, anchor), 0) + 1
                if named:
                    child_key = scope + "." + anchor
                    index = 2
                    while child_key in self.units:
                        child_key = scope + "." + anchor + "#" + str(index)
                        index += 1
                else:
                    child_key = _key(key, field, anchor, str(index))
                self.parents[child] = node
                child_scope = scope
                if isinstance(node, ast.arguments) and field in ("defaults", "kw_defaults"):
                    child_scope = self.scopes[self.parents[node]]
                elif field == "decorator_list":
                    child_scope = self.scopes[node]
                self.add(child, child_key, child_scope)
                row["edges"].append(_edge(child_key, "part", field=field))

        # Some groupings (arguments, comprehension, withitem, match_case)
        # lack Python positions. Use their children's bounding span.
        if isinstance(node, ast.Module):
            last = max(1, len(self.lines) - 1)
            start, end = (1, 0), (last, len(self.data) - self.lines[last-1])
        elif hasattr(node, "lineno"):
            start, end = (node.lineno, node.col_offset), (node.end_lineno, node.end_col_offset)
        elif row["edges"]:
            children = [self.units[e["target"]] for e in row["edges"]]
            start = min((r["span"][0], r["columns"][0]) for r in children)
            end = max((r["span"][1], r["columns"][1]) for r in children)
        else:
            parent = self.parents[node]
            start = end = (parent.lineno, parent.col_offset)
        row["span"] = [start[0], end[0]]
        row["columns"] = [start[1], end[1]]
        fragment = self.data[self.lines[start[0]-1]+start[1]:self.lines[end[0]-1]+end[1]]
        row["digest"] = _hash(fragment)

    def link(self, node, target, kind, **details):
        self.units[self.keys[node]]["edges"].append(_edge(target, kind, **details))

    def gate(self, node, test, when, plane="statement"):
        self.link(node, self.keys[test], "condition", when=when, plane=plane)

    def suite(self, statements, gates=(), loop=None):
        """Keep previous exits grouped by site. A continue consumes only the
        rest of this pass. A break also bypasses this loop's else. Neither is
        an exit from the enclosing block. Inner loops consume their own exits.
        """
        exits = []
        for stmt in statements:
            for test, when in gates:
                self.gate(stmt, test, when)
            for prev in exits:
                self.gate(stmt, prev, "not-taken", "transfer")
            if isinstance(stmt, _TRANSFERS):
                exits.append(stmt)
                if isinstance(stmt, (ast.Break, ast.Continue)):
                    self.link(stmt, self.keys[loop], "transfer",
                              when="resume" if isinstance(stmt, ast.Continue) else "leave")
            elif isinstance(stmt, ast.If):
                exits.extend(self.suite(stmt.body, [(stmt.test, "true")], loop))
                exits.extend(self.suite(stmt.orelse, [(stmt.test, "false")], loop))
            elif isinstance(stmt, _LOOPS):
                repeat = isinstance(stmt, ast.While)
                test = stmt.test if repeat else stmt.iter
                self.units[self.keys[test]]["multiplicity"] = "unknown"
                if not repeat:
                    self.gate(stmt.target, test, "item")
                terms = self.suite(stmt.body, [(test, "true" if repeat else "item")], test)
                after = [(test, "false" if repeat else "exhausted")]
                for term in terms:
                    if not isinstance(term, ast.Continue):
                        after.append((term, "not-taken"))
                    if isinstance(term, (ast.Return, ast.Raise)):
                        exits.append(term)
                exits.extend(self.suite(stmt.orelse, after, loop))
            elif isinstance(stmt, (ast.With, ast.AsyncWith)):
                exits.extend(self.suite(stmt.body, [(i.context_expr, "entered") for i in stmt.items], loop))
            elif isinstance(stmt, (ast.Try, ast.TryStar)):
                # Exception selection, suppression and finally overrides need
                # runtime evidence. Do not treat a caught raise as a return.
                self.unknown(stmt, "exception-flow")
                body = self.suite(stmt.body, loop=loop)
                exits.extend(x for x in body if not isinstance(x, ast.Raise))
                for handler in stmt.handlers:
                    exits.extend(self.suite(handler.body, [(handler.type or stmt.body[0], "caught")], loop))
                exits.extend(self.suite(stmt.orelse, [(stmt.body[-1], "normal")], loop))
                exits.extend(self.suite(stmt.finalbody, loop=loop))
            elif isinstance(stmt, ast.Match):
                previous = []
                for case in stmt.cases:
                    gateset = [*previous, (case.pattern, "matched")]
                    if case.guard:
                        self.gate(case.guard, case.pattern, "matched")
                        gateset.append((case.guard, "true"))
                    exits.extend(self.suite(case.body, gateset, loop))
                    previous.append((case.pattern, "case-rejected"))
            elif isinstance(stmt, _DEFS):
                self.suite(stmt.body)
        return exits

    def expression(self, node):
        if isinstance(node, ast.IfExp):
            self.gate(node.body, node.test, "true", "expression")
            self.gate(node.orelse, node.test, "false", "expression")
        elif isinstance(node, ast.BoolOp):
            for prev, item in zip(node.values, node.values[1:]):
                self.gate(item, prev, "true" if isinstance(node.op, ast.And) else "false", "expression")
        elif isinstance(node, ast.Compare):
            for prev, item in zip(node.comparators, node.comparators[1:]):
                self.gate(item, prev, "previous-comparison-passed", "expression")
        elif isinstance(node, _COMPS):
            gate = None
            for generator in node.generators:
                if gate:
                    self.gate(generator.iter, *gate, "expression")
                gate = generator.iter, "item"
                self.gate(generator.target, *gate, "expression")
                self.units[self.keys[generator.iter]]["multiplicity"] = "unknown"
                for condition in generator.ifs:
                    self.gate(condition, *gate, "expression")
                    gate = condition, "true"
            for value in [node.key, node.value] if isinstance(node, ast.DictComp) else [node.elt]:
                self.gate(value, *gate, "expression")
        elif isinstance(node, ast.arguments):
            args = node.posonlyargs + node.args
            pairs = zip(args[len(args)-len(node.defaults):], node.defaults)
            for arg, default in [*pairs, *zip(node.kwonlyargs, node.kw_defaults)]:
                if default is not None:
                    # The expression is evaluated at definition. Its value
                    # reaches the argument only when the caller omits it.
                    self.link(arg, self.keys[default], "default", when="omitted", plane="binding")

    def unknown(self, node, reason):
        key = _key(self.keys[node], "unknown", reason)
        self.units[key] = {**self.units[self.keys[node]], "kind": "unknown",
                           "reason": reason, "provenance": "unknown", "edges": []}
        self.link(node, key, "unknown")

    def lookup(self, node):
        """Lexical candidates, without interpreting arbitrary Python. In
        particular an unqualified attribute is never joined on suffix alone.
        """
        scope = self.scopes[node]
        if isinstance(node, ast.Name):
            while scope:
                keys = self.bindings.get((scope, node.id))
                if keys:
                    if scope != self.scopes[node]:
                        return keys
                    # Do not introduce a cycle from a straight-line x = f(x)
                    # to itself or to later writes. Inside a loop a later
                    # write can reach this load on a subsequent pass.
                    parent = self.parents[node]
                    while parent is not self.tree and not isinstance(parent, _BLOCKS):
                        parent = self.parents[parent]
                    cutoff = ((parent.end_lineno, parent.end_col_offset) if isinstance(parent, _LOOPS)
                              else (node.lineno, node.col_offset))
                    return [k for k in keys if not isinstance(self.nodes[k], _ASSIGNMENTS)
                            or (self.nodes[k].end_lineno, self.nodes[k].end_col_offset) <= cutoff]
                scope = self.outer.get(scope)
        if isinstance(node, ast.Attribute):
            bases = []
            if isinstance(node.value, ast.Name):
                if node.value.id in ("self", "cls"):
                    bases = [self.outer.get(scope, "")]
                else:
                    bases = [self.imports.get(k, k) for k in self.lookup(node.value)]
            elif isinstance(node.value, ast.Call):
                bases = self.lookup(node.value.func)
            return [f"{base}.{node.attr}" for base in bases if f"{base}.{node.attr}" in self.units]
        if isinstance(node, ast.Lambda):
            return [self.keys[node]]
        return []

    def resolve(self, routes):
        self.outer = {self.keys[n]: s for n, s in self.scopes.items() if isinstance(n, _SCOPES)}
        self.suite(self.tree.body)
        for node, key in self.keys.items():
            self.expression(node)
            if isinstance(node, ast.Call):
                candidates = self.lookup(node.func)
                seen = 0
                for original in candidates:
                    target = self.imports.get(original, original)
                    if target not in self.units or self.units[target]["kind"] not in _CALLABLE:
                        continue
                    # Instantiation does not invoke every method. In
                    # particular REST can use an MCP-decorated function
                    # without traversing the MCP lead-delivery middleware.
                    if self.units[target]["kind"] == "ClassDef":
                        target += ".__init__"
                        if target not in self.units:
                            continue
                    self.link(node, target, "call", status="possible")
                    seen += 1
                    if target in _PORTS:
                        service, position = _PORTS[target]
                        path = (node.args[position] if len(node.args) > position else
                                next((kw.value for kw in node.keywords if kw.arg == "path"), None))
                        route = routes.get((service, path.value)) if isinstance(path, ast.Constant) else None
                        if route:
                            self.link(node, route, "dispatch", status="possible")
                        else:
                            self.unknown(node, "route")
                if not seen or seen != len(candidates):
                    self.unknown(node, "external-or-dynamic-call")
            elif isinstance(node, (ast.Attribute, ast.Name)) and (
                    isinstance(node.ctx, ast.Load) or isinstance(self.parents[node], ast.AugAssign)):
                parent = self.parents[node]
                for original in self.lookup(node):
                    target = self.imports.get(original, original)
                    if target not in self.units or self.units[target]["kind"] == "Module":
                        target = original
                    # The portal's table contains *all* REST handlers.
                    # Follow the selected cell at each entry below.
                    if self.scopes[node] == "py:app.rest" and isinstance(node, ast.Name) and node.id == "REST":
                        continue
                    if self.units[target]["kind"] in _CALLABLE:
                        if isinstance(parent, ast.Call) and parent.func == node:
                            continue
                        self.link(node, target, "reference", status="possible")
                    else:
                        self.link(node, target, "binding", status="possible")


_CALLABLE = {"FunctionDef", "AsyncFunctionDef", "Lambda", "ClassDef"}
# The gateway's socket adapters. The position is the path, never the
# user-supplied body. Unrecognized destinations remain unknown.
_PORTS = {"py:core.bank_request": ("bank", 1), "py:app.bank_call": ("bank", 0),
          "py:research._request": ("research", 1), "py:research.call": ("research", 1),
          "py:library.request": ("library", 1), "py:library.call": ("library", 1),
          "py:lessons.request": ("lessons", 1), "py:lessons.call": ("lessons", 1)}


def _entry(units, key, target, wrappers=()):
    """An entry is a possible path via its own transport, never proof of invocation."""
    if key in units:
        raise ValueError(f"duplicate entry {key}")
    edges = [_edge(target, "implementation", status="possible")]
    units[key] = {**units[target], "kind": key.partition(":")[0], "edges": edges}
    for wrapper in wrappers:
        if wrapper in units:
            edges.append(_edge(wrapper, "middleware", status="possible"))
        else:
            missing = _key(key, wrapper)
            units[missing] = {**units[key], "kind": "unknown", "reason": "middleware",
                              "provenance": "unknown", "edges": []}
            edges.append(_edge(missing, "unknown"))


def _routes(units, source, service, registered):
    """Join the service's literal dispatch tables. Keep routes opaque even
    inside the raw map. Do not give every route all its siblings' consumers.
    """
    routes = {}
    for node in source.keys:
        if isinstance(node, ast.Dict):
            for key, value in zip(node.keys, node.values):
                if isinstance(key, ast.Constant) and key.value in registered:
                    routes[key.value] = source.keys[value]
    if "/status" in registered:
        routes["/status"] = source.module + ".Handler.do_GET"
    if set(routes) != set(registered):
        raise ValueError(f"unmapped registered route in {service}")
    wrapper = source.module + ".Handler." + ("run" if service == "lessons" else "handle_one")
    result = {}
    for path, target in routes.items():
        key = "service:" + service + ":" + _key(path)
        _entry(units, key, target, [wrapper])
        result[service, path] = key
    return result


def _tools(source):
    """Decorated functions and the literal registration loops used by Ops."""
    for node, key in source.keys.items():
        if isinstance(node, _DEFS) and any(isinstance(d, ast.Call) and isinstance(d.func, ast.Attribute)
                                           and d.func.attr == "tool" for d in node.decorator_list):
            yield node.name, key
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Call)
                and isinstance(node.func.func, ast.Attribute) and node.func.func.attr == "tool"
                and len(node.args) == 1 and isinstance(node.args[0], ast.Name)
                and isinstance(source.parents[node], ast.Expr)
                and not isinstance(source.parents[source.parents[node]], ast.For)):
            name = node.args[0]
            target, = source.lookup(name)
            yield name.id, target
        if isinstance(node, ast.For) and isinstance(node.iter, ast.Tuple) and isinstance(node.target, ast.Name):
            for stmt in node.body:
                if not isinstance(stmt, ast.Expr) or not isinstance(stmt.value, ast.Call):
                    continue
                f = stmt.value.func
                if (isinstance(f, ast.Call) and isinstance(f.func, ast.Attribute) and f.func.attr == "tool"
                        and len(stmt.value.args) == 1 and isinstance(stmt.value.args[0], ast.Name)
                        and stmt.value.args[0].id == node.target.id):
                    for name in node.iter.elts:
                        target, = source.lookup(name)
                        yield name.id, target


def _rest(source):
    for node, scope in source.scopes.items():
        if isinstance(node, ast.DictComp) and scope.endswith(".register") and isinstance(node.key, ast.Attribute):
            if node.key.attr == "__name__" and isinstance(node.generators[0].iter, ast.Tuple):
                for name in node.generators[0].iter.elts:
                    target, = source.lookup(name)
                    yield name.id, target
        if not isinstance(node, ast.Dict):
            continue
        parent = source.parents[node]
        if not ((isinstance(parent, ast.Assign) and any(isinstance(t, ast.Name) and t.id == "REST" for t in parent.targets))
                or (scope.endswith(".register") and isinstance(parent, ast.Return))):
            continue
        for name, value in zip(node.keys, node.values):
            if isinstance(name, ast.Constant) and isinstance(value, ast.Tuple) and len(value.elts) == 2:
                yield name.value, source.keys[value.elts[0]]


def build(root: Path) -> dict:
    """Build once per checkout. Self-indexing stops at the same finite set of
    source identities. No generated artifact or earlier map is an input.
    """
    root = root.resolve()
    server = root / "CascadeServer"
    register = json.loads((server / "config/surface.json").read_bytes())
    units, routes = {}, {}
    gateway = server / "gateway/cascade_gateway"
    sources = [_Source(units, root, file) for file in sorted(gateway.glob("*.py"))]
    for service, registered in sorted(register["services"].items()):
        if not service.isidentifier():
            raise ValueError("invalid service name")
        file = server / service / f"cascade_{service}_service.py"
        source = _Source(units, root, file)
        sources.append(source)
        routes.update(_routes(units, source, service, registered))
    for source in sources:
        source.resolve(routes)
        for name, target in _tools(source):
            _entry(units, "tool:" + name, target, ["py:app.Auth.__call__", "py:app.RecordedMCP.call_tool"])
        for name, target in _rest(source):
            _entry(units, "rest:" + name, target, ["py:app.Auth.__call__", "py:app.rest"])
    tools = {key[5:] for key in units if key.startswith("tool:")}
    rest = {key[5:] for key in units if key.startswith("rest:")}
    if tools != register["tools"].keys() or rest - tools != register["rest"].keys():
        raise ValueError(f"gateway and registered tool or REST populations differ {tools ^ register['tools'].keys()}, {(rest - tools) ^ register['rest'].keys()}")
    if "py:structure_map.build" in units:
        key = "generator:" + VERSION
        _entry(units, key, "py:structure_map")
        units[key]["boundary"] = "one static source pass"
    return units


def project(units, permitted):
    """Induced static graph for internal calculation. The caller supplies
    independently allowed unit IDs, including guards. No automatic closure.
    Discard all unfiltered spans, hashes, positions and source identifiers.
    Only tool names and opaque local references survive. This cannot certify
    eligibility, completeness, absence of effects or feasibility.
    """
    names = {key: key if key.startswith("tool:") else _key(key)
             for key in sorted(set(permitted)) if key in units}
    return {names[k]: {"kind": units[k]["kind"],
                       "edges": [dict(edge, target=names[edge["target"]]) for edge in units[k]["edges"]
                                 if edge["target"] in names]}
            for k in names}


def conditions(units):
    """A compact second index. Each term is a predicate on its target,
    including the target's own gates. Keep negated and alternative groups
    intact. An empty list means no recorded syntax gate. Dynamic calls and
    exception outcomes still need independent evidence.
    """
    within = {e["target"]: key for key, row in units.items() for e in row["edges"] if e["kind"] == "part"}
    result = {}
    for key, row in units.items():
        terms = [e for e in row["edges"] if e["kind"] in ("condition", "default")]
        owner = within.get(key)
        if owner is not None and units[owner]["kind"] not in _CALLABLE:
            terms.append(_edge(owner, "within"))
        result[key] = terms
    return result


def consumers(*graphs, seeds):
    """Inclusive reverse reach. Pass old and new maps for a removal or edit.
    A fresh reverse pass on a projection never inherits invisible postings.
    """
    reverse = defaultdict(set)
    for units in graphs:
        for key, row in units.items():
            for edge in row["edges"]:
                reverse[edge["target"]].add(key)
    seen = set(seeds)
    pending = list(seen)
    while pending:
        for key in reverse[pending.pop()] - seen:
            seen.add(key)
            pending.append(key)
    return seen
