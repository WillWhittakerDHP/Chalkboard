"""Scratch (JC-3.4, inventory #46): the prime reading of the served edition in each plane, aggregates only.
args: [against REVISION9]  compare each plane with the lists kept for an earlier edition."""
import contextlib
import io
import json
import pathlib
import sys
import time

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402

OUT = REPO / ".work" / "jc34-score"
MASKS = [["--layers", "statement"], ["--layers", "body"], ["--layers", "proof"], ["--layers", "statement,body"],
         ["--layers", "statement,body,proof"], ["--layers", "statement,body,proof", "--direct-only"]]


def main():
    home = D.EDITION.resolve()
    doc = json.loads((home / "EDITION.json").read_text())
    rev = str(doc.get("revision"))[:9]
    then = sys.argv[2] if len(sys.argv) > 2 and sys.argv[1] == "against" else None
    (OUT / rev).mkdir(parents=True, exist_ok=True)
    print(json.dumps({"edition": home.name, "revision": doc.get("revision"), "lists_kept_for": sorted(p.name for p in OUT.iterdir())}))
    first = True
    for mask in MASKS:
        tag = "-".join(x.strip("-").replace(",", "+") for x in mask if x != "--layers")
        path, t, buf = OUT / rev / f"{tag}.jsonl", time.time(), io.StringIO()
        extra = ["--against", str(OUT / then / f"{tag}.jsonl")] if then else []
        with contextlib.redirect_stdout(buf):
            D.main(["--from", str(home), "score", *mask, *extra, "--out", str(path)])
        got = json.loads(buf.getvalue())
        if first:
            print(json.dumps({"of": got["of"], "primes": got["primes"]}))
            first = False
        for k in ("of", "schema", "means", "primes", "written", "population", "considered"):
            got.pop(k, None)
        if not got.get("why_not"):
            got.pop("why_not", None)
        print(json.dumps({"plane": tag, "secs": round(time.time() - t, 1), **got}))


if __name__ == "__main__":
    main()
