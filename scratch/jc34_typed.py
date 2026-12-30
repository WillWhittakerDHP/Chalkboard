"""Scratch (JC-3.4, 34-V51.2): the typed references of the served edition, kept as data so that a table computed from them
can be computed again by someone else.  Writes scratch/jc34_typed_<revision>.json: the edition's identity, the names in
order, and for each declaration the declarations it refers to with the layers of each reference (the low three bits are
statement, body, proof for the declaration's own references; the next three the same for its generated parts).  Prints
the file's digest and, for each plane, the number of references and the digest of the score rows."""
import hashlib
import json
import pathlib
import sys

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402

g = D.load(str(D.EDITION.resolve()))
of = D.identity(g)
order = sorted(range(len(g.names)), key=g.names.__getitem__)
at = {i: k for k, i in enumerate(order)}
doc = {"of": of, "bits": {"statement": 1, "body": 2, "proof": 4, "generated_parts": "the same, times 8"},
       "complete": D.standing(g)[0], "names": [g.names[i] for i in order],
       "kinds": [g.rows[i].get("kind") for i in order],
       "refers_to": [sorted([at[j], b] for j, b in g.out[i].items()) for i in order]}
text = json.dumps(doc, ensure_ascii=False, separators=(",", ":"), sort_keys=True)
path = REPO / "scratch" / f"jc34_typed_{str(of.get('revision'))[:9]}.json"
path.write_text(text + "\n", encoding="utf-8")
planes = {}
for layers, direct in ((["statement"], False), (["body"], False), (["proof"], False), (["statement", "body"], False),
                       (list(D.LAYERS), False), (list(D.LAYERS), True)):
    adj = g.view(layers, direct)
    par = [sorted(set(adj[i]) - {i}) for i in range(len(adj))]
    planes[",".join(layers) + (" direct only" if direct else "")] = {
        "references": sum(map(len, par)),
        "parents_sha256": hashlib.sha256("".join(g.names[i] + "\t" + " ".join(g.names[j] for j in sorted(par[i], key=g.names.__getitem__)) + "\n"
                                                 for i in order).encode("utf-8")).hexdigest()}
print(json.dumps({"written": path.name, "bytes": len(text) + 1, "sha256": hashlib.sha256((text + "\n").encode("utf-8")).hexdigest(),
                  "of": of, "declarations": len(order), "typed_references": sum(map(len, doc["refers_to"])), "planes": planes}))
