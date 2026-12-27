"""Import census of a corpus tree: cross-subject imports, reciprocal pairs, components.

    import_census.py ROOT [--without-controls] [--json OUT]

ROOT holds CascadeMemory/.  A file is a .lean file under it, outside consolidation/ (tools) and Calibration/ (this work).
Area: the first directory.  Folder: every directory that holds a file.  An import line counts when it names a file of the
population.  Direction: from the imported file (supplier) to the importing one (client).  Standard library only."""
import argparse, collections, json, os, pathlib, re, sys


def components(nodes, out):
    """Tarjan, iterative: the strongly connected components."""
    index, low, on, stack, res, n = {}, {}, set(), [], [], 0
    for root in nodes:
        if root in index:
            continue
        work = [(root, iter(out[root]))]
        index[root] = low[root] = n; n += 1; stack.append(root); on.add(root)
        while work:
            v, it = work[-1]
            for w in it:
                if w not in index:
                    index[w] = low[w] = n; n += 1; stack.append(w); on.add(w)
                    work.append((w, iter(out[w])))
                    break
                if w in on:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    low[work[-1][0]] = min(low[work[-1][0]], low[v])
                if low[v] == index[v]:
                    c = []
                    while True:
                        w = stack.pop(); on.discard(w); c.append(w)
                        if w == v:
                            break
                    res.append(c)
    return res


def census(root, controls=True):
    base = pathlib.Path(root)
    files = {}
    for d, _, fs in os.walk(base / "CascadeMemory"):
        for f in fs:
            r = os.path.relpath(os.path.join(d, f), base)
            top = r.split(os.sep)[1]
            if f.endswith(".lean") and top not in ("consolidation", "Calibration") and (controls or top != "Controls"):
                files[r[:-5].replace(os.sep, ".")] = r
    edges = []
    for m, r in files.items():
        text = re.sub(r"/-.*?-/", "", (base / r).read_text(encoding="utf-8"), flags=re.S)
        for i in re.findall(r"^(?:public )?import\s+(\S+)", text, re.M):
            if i in files:
                edges.append((i, m))
    out = {"files": len(files), "imports": len(edges)}
    group = {"area": lambda m: m.split(".")[1], "folder": lambda m: m.rsplit(".", 1)[0], "file": lambda m: m}
    for name, g in group.items():
        nodes = sorted({g(m) for m in files})
        cross = [(g(a), g(b)) for a, b in edges if g(a) != g(b)]
        pairs = collections.Counter(cross)
        adj = collections.defaultdict(set)
        for a, b in pairs:
            adj[a].add(b)
        comp = components(nodes, adj)
        out[name] = {"groups": len(nodes), "cross_lines": len(cross), "ordered_pairs": len(pairs),
                     "reciprocal_pairs": sum((b, a) in pairs for a, b in pairs) // 2,
                     "largest_component": max(map(len, comp))}
        if name == "area":
            h = {k: n for k, n in pairs.items() if "Histories" in k}
            out["Histories"] = {"areas_touched": len({x for k in h for x in k} - {"Histories"}),
                                "Histories_imports_Inquiry": pairs["Inquiry", "Histories"],
                                "Inquiry_imports_Histories": pairs["Histories", "Inquiry"]}
    return out


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("root"); ap.add_argument("--without-controls", action="store_true"); ap.add_argument("--json")
    a = ap.parse_args()
    r = census(a.root, not a.without_controls)
    if a.json:
        pathlib.Path(a.json).write_text(json.dumps(r, indent=1) + "\n")
    print(json.dumps(r, indent=1))
