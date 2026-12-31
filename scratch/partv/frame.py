"""How many unresolved families could show an import or a universe tradeoff.  Counts only: no name, file or id is printed.
    python3 frame.py CHECKOUT                       import tradeoffs, from the consolidation index and the sources
    python3 frame.py CHECKOUT LEVELS.json ROOMS.txt also universe levels ({declaration: statement as Lean prints it, or null}) and
                                                    how many families are already named in the public rooms"""
import collections, functools, json, pathlib, re, sys
sys.setrecursionlimit(100000)
root = pathlib.Path(sys.argv[1])
fam = {}
for f in sorted((root / "CascadeMemory/consolidation/index").glob("families.*.json")):
    fam.update(json.loads(f.read_text()))
src = {p.relative_to(root).as_posix(): p.read_text() for p in (root / "CascadeMemory").rglob("*.lean")}
mod = {p[:-5].replace("/", "."): p for p in src}
direct = {p: {mod[m] for m in re.findall(r"^\s*(?:public\s+)?import\s+([\w.«»]+)", t, re.M) if m in mod} for p, t in src.items()}
said = json.loads(pathlib.Path(sys.argv[2]).read_text()) if len(sys.argv) > 2 else {}
rooms = pathlib.Path(sys.argv[3]).read_text() if len(sys.argv) > 3 else ""


@functools.cache
def closure(p):
    return frozenset().union({p}, *(closure(q) for q in direct[p]))


def levels(s):
    v = re.findall(r"\b(?:Type|Sort)\b(?:\s+(\d+|[a-z][\w.']*|\([^)]*\)))?", s)
    return ("fixed " if any(x in ("", "0", "1") for x in v) else "") + ("polymorphic" if any(x not in ("", "0", "1") for x in v) else "")


def named(m):
    short = m["name"].split(".")[-1]
    return len(short) > 3 and re.search(r"(?<![\w.])" + re.escape(short) + r"(?!\w)", rooms) is not None


n = collections.Counter()
for v in fam.values():
    ms = [m for m in v["members"] if m["file"] in src]
    if v["standing"]["status"] != "not consolidated" or len(ms) < 2:
        continue
    files = {m["file"] for m in ms}
    # whichever file keeps the declaration, clients of some other file must import more than they do now
    imp = len(files) > 1 and all(any(closure(a) - closure(b) - {b} for b in files if b != a) for a in files)
    uni = len({levels(said[m["name"]]) for m in ms if said.get(m["name"])} - {""}) > 1
    n["unresolved families with two members in the research tree"] += 1
    n["import tradeoff"] += imp
    if said:
        n["universe tradeoff (at least)"] += uni
        n["either"] += imp or uni
    if rooms:
        o = any(map(named, ms))
        n["either, named in the rooms"] += (imp or uni) and o
        n["either, not named there"] += (imp or uni) and not o
        n["universe tradeoff, not named there"] += uni and not o
for k, c in n.items():
    print(f"{c:5d}  {k}")
if said:
    print(f"{sum(s is not None for s in said.values()):5d}  of {len(said)} members had a statement to read")
