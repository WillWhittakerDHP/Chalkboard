import os, re, sys, hashlib
files = []
for d, _, fs in os.walk("CascadeMemory"):
    files += [os.path.join(d, f) for f in fs if f.endswith(".lean")]
h = hashlib.sha256()
for p in sorted(files):
    h.update(p.encode()); h.update(open(p, "rb").read())
print("TREE", h.hexdigest(), len(files))
pats = sys.argv[1:]
for p in sorted(files):
    for n, line in enumerate(open(p, encoding="utf-8").read().split("\n"), 1):
        if any(re.search(x, line) for x in pats):
            print(p[14:], n, line.strip()[:170])
for f in ["CascadeMemory/Agreement/Rejoining/" + x + ".lean" for x in ["Reconstruction", "RealizablePart", "CutFamilies", "ListedReconstruction"]]:
    print(f, hashlib.sha256(open(f, "rb").read()).hexdigest()[:16])
