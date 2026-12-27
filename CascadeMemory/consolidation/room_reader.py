#!/usr/bin/env python3
"""Read a mathematical population.  Everything there is to read is in the files beside this program, or in the program itself.

    about                         what this population holds and what is shown of it
    list [PREFIX] [--kind K]      its declarations
    search WORD … [--in FIELD]    declarations whose name, statement or docstring has all the words, best matches first
    show NAME …                   one declaration: what it says and, where shown, its body, docstring, uses and proof
    uses NAME | used-by NAME      what it refers to, and what refers to it, by layer
    landscape [PART]              the population by area: its most used constructions and its unused results
    leads [--in PREFIX]           structural leads, where this population has them

Lists take --offset N and --limit N and say where the next page starts.  An empty answer is about this population alone."""
import argparse
import base64
import collections
import gzip
import json
import os
import pathlib
import re
import sys
import time

HERE = pathlib.Path(__file__).resolve().parent
PACKED = None               # a packed reader carries its table here
FIELDS = ("name", "sig", "doc")


def confine(home):
    """From here on this process opens nothing outside `home`, starts no program and uses no network: a question that the
    table cannot answer has nowhere else to go.  This confines the program, not whoever runs it."""
    allowed = tuple({str(home) + os.sep, *(os.path.realpath(p) + os.sep for p in (sys.prefix, sys.base_prefix, os.path.dirname(os.__file__)))})

    def hook(event, args):
        if event == "open" and isinstance(args[0], (str, bytes)):
            path = os.path.realpath(os.fsdecode(args[0]))
            if not (path + os.sep).startswith(allowed):
                raise PermissionError(f"outside this population: {path}")
        elif event.startswith(("socket.", "subprocess.", "os.system", "os.exec", "os.posix_spawn", "os.fork", "ctypes.")):
            raise PermissionError(f"outside this population: {event}")
    sys.addaudithook(hook)


def table():
    raw = base64.b64decode(PACKED) if PACKED else (HERE / "table.json.gz").read_bytes()
    return json.loads(gzip.decompress(raw))


def record(entry):
    """What was asked and what was given back, for the measurement of a trial; a packed reader in a read-only place keeps none."""
    try:
        with (HERE / "log.jsonl").open("a", encoding="utf-8") as fh:
            fh.write(json.dumps({"at": round(time.time(), 1), **entry}, ensure_ascii=False) + "\n")
    except OSError:
        pass


class Table:
    def __init__(self, doc):
        self.doc, self.rows = doc, doc["declarations"]
        self.at = {r["name"]: r for r in self.rows}
        self.users = collections.defaultdict(dict)
        for r in self.rows:
            for layer, ns in (r.get("uses") or {}).items():
                for n in ns:
                    self.users[n].setdefault(r["name"], []).append(layer)

    def find(self, name):
        if name in self.at:
            return self.at[name]
        tail = [n for n in self.at if n.endswith("." + name)]
        if len(tail) == 1:
            return self.at[tail[0]]
        raise SystemExit(json.dumps({"name": name, "found": False, "ends_in_it": sorted(tail)[:10]}, ensure_ascii=False))


def line(r):
    return {k: r[k] for k in ("name", "kind", "sig") if k in r}


def paged(items, a, key="items"):
    hi = a.offset + a.limit
    return {"count": len(items), "next_offset": hi if hi < len(items) else None, key: items[a.offset:hi]}


def within(r, prefix):
    return prefix is None or any(x == prefix or x.startswith(prefix + ".") for x in (r["name"], r.get("module") or ""))


def ask_list(t, a):
    return paged([line(r) for r in t.rows if within(r, a.words[0] if a.words else None) and (not a.kind or r["kind"] == a.kind)], a)


def ask_search(t, a):
    words = [w.lower() for w in a.words]
    common = collections.Counter()
    hits = []
    for r in t.rows:
        text = {f: (r.get(f) or "").lower() for f in FIELDS if not a.field or f == a.field}
        for w in words:
            common[w] += any(w in x for x in text.values())
        if words and all(any(w in x for x in text.values()) for w in words):
            hits.append((r, text))

    def weight(h):
        r, text = h
        s = 0.0
        for w in words:
            rare = 1 / (1 + common[w])
            s += rare * (4 * (w in re.split(r"[._]", text.get("name", ""))) + 2 * (w in text.get("name", "")) + (w in text.get("sig", "")) + (w in text.get("doc", "")))
        return (-s, len(r.get("sig") or ""), r["name"])
    return paged([line(r) for r, _ in sorted(hits, key=weight)], a)


def ask_show(t, a):
    return {"declarations": [t.find(n) for n in a.words]}


def ask_uses(t, a):
    r = t.find(a.words[0])
    if a.cmd == "uses":
        layers = collections.defaultdict(list)
        for layer, ns in (r.get("uses") or {}).items():
            for n in ns:
                layers[n].append(layer)
    else:
        layers = t.users.get(r["name"], {})
    res = {"name": r["name"], "layers_shown": t.doc["shown"]["layers"], **paged([{**line(t.at[n]), "layers": ls} for n, ls in sorted(layers.items())], a)}
    if not layers:
        res["nothing"] = "nothing in this population, in the layers shown"
    return res


def ask_landscape(t, a):
    areas = collections.defaultdict(list)
    for r in t.rows:
        m = (r.get("module") or r["name"]).split(".")
        depth = len(a.words[0].split(".")) + 1 if a.words else 2
        if within(r, a.words[0] if a.words else None):
            areas[".".join(m[:depth])].append(r)
    out = []
    for k, rs in sorted(areas.items()):
        used = sorted(rs, key=lambda r: (-len(t.users.get(r["name"], ())), r["name"]))
        out.append({"area": k, "declarations": len(rs), "kinds": dict(collections.Counter(r["kind"] for r in rs)),
                    "most_used": [r["name"] for r in used[:5] if t.users.get(r["name"])],
                    "used_by_nothing": sum(1 for r in rs if not t.users.get(r["name"]))})
    return paged(out, a, "areas")


def ask_leads(t, a):
    if "leads" not in t.doc:
        return {"leads": None, "note": "this population is given without leads"}
    return paged([x for x in t.doc["leads"] if not a.words or any(within(t.at[n], a.words[0]) for n in x["names"] if n in t.at)], a, "leads")


def ask_about(t, a):
    return {k: v for k, v in t.doc.items() if k not in ("declarations", "leads")}


ASK = {"about": ask_about, "list": ask_list, "search": ask_search, "show": ask_show, "uses": ask_uses, "used-by": ask_uses,
       "landscape": ask_landscape, "leads": ask_leads}


def names_in(x, known):
    if isinstance(x, str):
        return {x} & known
    if isinstance(x, dict):
        x = x.values()
    return set().union(*(names_in(v, known) for v in x)) if isinstance(x, (list, tuple, type({}.values()))) and x else set()


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=list(ASK))
    ap.add_argument("words", nargs="*")
    ap.add_argument("--in", dest="field", choices=FIELDS)
    ap.add_argument("--kind")
    ap.add_argument("--offset", type=int, default=0)
    ap.add_argument("--limit", type=int, default=25)
    a = ap.parse_args(argv)
    confine(HERE)
    t = Table(table())
    if a.cmd not in t.doc["instruments"] and a.cmd != "about":
        record({"asked": a.cmd, "refused": True})
        raise SystemExit(json.dumps({"instrument": a.cmd, "note": "not among the instruments given with this population", "given": t.doc["instruments"]}))
    if a.cmd in ("show", "uses", "used-by") and not a.words:
        raise SystemExit("which declaration?")
    res = ASK[a.cmd](t, a)
    got = sorted(names_in({k: v for k, v in res.items()}, set(t.at)))
    record({"asked": a.cmd, "words": a.words, "stage": t.doc["stage"], "opened" if a.cmd == "show" else "listed": got})
    print(json.dumps(res, indent=1, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
