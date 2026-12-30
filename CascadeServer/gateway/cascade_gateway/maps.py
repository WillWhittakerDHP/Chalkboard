"""Scoped source traces. Raw implementation nodes are for offline engineering only."""
from __future__ import annotations

from functools import cache
import hashlib
import json
import sys

from . import core as C, facts, map_index as I, procedures

VERSION = "navigation/1"


def digest(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()


def generate(root, target):
    """One version and one checked installation. Do not include private unit IDs in a public response."""
    from . import structure_map
    raw = structure_map.build(root)
    surface = json.loads((target / "surface.json").read_bytes())["tools"]
    source = root / "CascadeMemory/consolidation"
    sys.path.insert(0, str(source))
    try:
        import dependencies as dep
        roles = procedures._load(target)
        names = [*("tool:" + k for k in surface), *roles]
        primes = I.labels(names, dep.prime_of)
    finally:
        sys.path.pop(0)
    # Nothing here is a gateway authorization. Branch tests and reverse consumers stay in the
    # static engineering map. Only registered names and their own public contracts are served.
    origins = {}
    for name, row in surface.items():
        key = "tool:" + name
        if raw[key]["kind"] != "tool":
            raise ValueError("unmatched registered capability")
        origins[key] = {"digest": digest(row), "source": "surface.json", "span": "/tools/" + name}
    data = {"revision": (target / "COMMIT").read_text().strip(), "version": VERSION,
            "generator": structure_map.VERSION, "procedures": digest(roles), "tools": origins,
            "prime_rule": dep.PRIMES, "primes": primes}
    (target / "navigation.json").write_text(json.dumps({"data": data, "digest": digest(data)}, sort_keys=True))


@cache
def verified():
    gateway = procedures.GATEWAY
    if not (gateway / "COMMIT").exists() and gateway.parent.name == "CascadeServer":
        return None
    record = json.loads((gateway / "navigation.json").read_bytes())
    data = record["data"]
    if (record["digest"] != digest(data) or data["version"] != VERSION
            or data["revision"] != (gateway / "COMMIT").read_text().strip()
            or data["procedures"] != digest(procedures.catalog())):
        raise ValueError("unmatched navigation set")
    return data


def link(target, kind, *, provenance="declared", condition="within assignment"):
    return dict(target=target, kind=kind, provenance=provenance, condition=condition)


def project(items, readings, bundle=None):
    """Call with eligible inputs only. No raw user postings, rankings or global checksum in the result."""
    units = {}
    for name, row in items.items():
        key = "tool:" + name
        trace = {"source": "surface.json", "span": "/tools/" + name, "digest": digest(row)}
        if bundle and bundle["tools"][key] != trace:
            raise ValueError("unmatched contract")
        target = row.get("verify")
        edges = [link("tool:" + target, "verify")] if target in items else []
        units[key] = {**trace, "edges": edges, "cost": row["cost"]}
    for key, row in readings.items():
        edges = [link(n, "requires") for n in row["requires"] if n in readings]
        edges += [link(n, "see also") for n in row["see_also"] if n in readings]
        edges += [link("tool:" + n, "permits lookup", condition="connection and mandate required")
                  for n in row.get("tools", ()) if n in items]
        units[key] = {"source": row["source"], "span": row["span"], "digest": row["digest"], "edges": edges}
    if bundle:
        for key, row in units.items():
            # JSON clients using binary64 would round these 61-bit labels.
            row["prime"] = str(bundle["primes"][key])
    return units


def page(links, more, context):
    """Check consistency over the eligible result. A cursor never establishes access."""
    version = digest([VERSION, context, links])
    start = 0
    if more is not None:
        index, _, tag = more.partition(".")
        if (not index.isascii() or not index.isdigit() or len(index) > 6
                or not 0 < int(index) < len(links) or tag != version):
            return {"restart": True}
        start = int(index)
    end = start + 3
    return {"links": links[start:end], "more_links": end < len(links), "view_digest": version,
            **({"more": f"{end}.{version}"} if end < len(links) else {})}


def navigate(units, key, backwards=False, more=None, context=None):
    if key not in units:
        return None
    node = units[key]
    parents = {k: sorted({e["target"] for e in v["edges"] if e["kind"] == "requires"}) for k, v in units.items()}
    exact = I.rows(parents)[key]
    if exact is not None and I.forward(key, parents) != exact["exponents"]:
        raise ValueError("route count mismatch")
    directions = ([dict(e, target=k) for k, row in units.items() for e in row["edges"] if e["target"] == key]
                  if backwards else node["edges"])
    ordered = sorted(directions, key=lambda e: (e["kind"], e["target"]))
    return {"id": key, **{k: v for k, v in node.items() if k != "edges"},
            **page(ordered, more, [context, key, backwards, node["digest"], exact]), "direction": "users" if backwards else "out",
            "plane": "mandatory procedure dependencies only", "routes": exact, "scope": "eligible procedures and contracts",
            "loss": "These links cannot confirm execution, mathematical necessity or authority."}


def mathematics(name, backwards, more=None, context=None):
    f = facts.served()
    row = f.get(name)
    if not row:
        return None
    direction = "used_by" if backwards else "uses"
    complete, reasons = f.complete
    neighbours = f.near(name, direction)
    samples = []
    for n in sorted(neighbours):
        layers = [k for k, bit in facts.BITS.items() if bit & neighbours[n]]
        samples.append(link(n, layers, provenance="compiled reference" if complete else "written summary",
                            condition="reference alone does not establish necessity"))
    return {"id": name, "direction": direction, "source": row.get("file"), "span": row.get("line"),
            "digest": row.get("digests"),
            **page(samples, more, [context, name, direction, row.get("digests"), complete, reasons]),
            "complete": complete, "loss": reasons, "scope": "served declaration graph",
            "verify": "inspect_definition", "continue": "trace_dependencies"}


def view(principal, assignment, who, role, kind, obj, items, readings, more=None, context=None):
    """No job, automatic dispatch, inbox, previous conversation or cross-principal search."""
    backwards = kind.endswith("-users")
    kind = kind.removesuffix("-users")
    try:
        bundle = verified()
        if kind == "mathematics":
            if not {"inspect_definition", "trace_dependencies"} <= items.keys() or not obj:
                return None
            C.require(principal, "inspect")
            return mathematics(obj, backwards, more, context)
        if kind == "collaboration":
            links = [link(name, action) for name, action in
                     (("commission_status", "resume"), ("workspace_list", "find current work")) if name in items]
            return {"id": who["participant_id"], "role": role, "phase": assignment["phase"],
                    "state": assignment["state"], "source": "/commission/status",
                    "span": "participant: self", "digest": digest([who, role, assignment["phase"], assignment["state"]]),
                    **page(links, more, [context, who, role, assignment["phase"], assignment["state"]]),
                    "scope": "current participant", "loss": "No launch, availability, independent review or acceptance inferred."}
        if kind not in ("instructions", "capabilities"):
            return None
        key = "tool:" + obj if kind == "capabilities" and obj else obj
        return navigate(project(items, readings, bundle), key, backwards, more, context)
    except (KeyError, TypeError, OSError, ValueError):
        raise C.GatewayError("Cannot verify the navigation set. Pause discovery and check the current build.") from None
