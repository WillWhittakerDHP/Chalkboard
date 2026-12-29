"""Scratch (JC-3.4, inventory #46 F2): the seventeen behaviours as replayable calls of dependencies.py on one case.
The case: the joint-reach exchange (State/Present/JointReach) and the well-formedness its proof passed through.
Each line is one call exactly as it can be made again, and the head of its answer.  args: [NAME-OF-A] [NAME-OF-B]"""
import contextlib
import io
import json
import pathlib
import sys
import tempfile
import time

REPO = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "CascadeMemory" / "consolidation"))
import dependencies as D  # noqa: E402


def short(v, depth=0):
    if isinstance(v, dict):
        return {k: short(x, depth + 1) for k, x in list(v.items())[:14 if depth == 0 else 6] if k not in ("means", "schema")}
    if isinstance(v, list):
        return [short(x, depth + 1) for x in v[:3]] + ([f"... {len(v)} in all"] if len(v) > 3 else [])
    if isinstance(v, str) and len(v) > 110:
        return v[:110] + "..."
    return v


def main():
    home = str(D.EDITION.resolve())
    A = sys.argv[1] if len(sys.argv) > 1 else "Cascade.State.Present.JointReach.carriesBoth_exchange"
    B = sys.argv[2] if len(sys.argv) > 2 else "Cascade.Organization.Supplier.Realization.organizational_atoms"
    C = "Cascade.State.Present.JointReach.exists_carriesBoth_iff"
    E = "Cascade.State.Present.JointReach.carriesBoth_symm"
    P = ["--in", "Cascade.State.Present.JointReach"]
    bans = pathlib.Path(tempfile.mkdtemp()) / "bans.json"
    bans.write_text(json.dumps([{"all": [B, C]}, {"any": [B, E]}]))
    calls = [
        ("certify", ["coverage"]),
        ("inherit", ["counts", A, "--show", "4"]),
        ("project (statement)", ["counts", A, "--layers", "statement", "--show", "4"]),
        ("project (proof)", ["counts", A, "--layers", "proof", "--show", "4"]),
        ("factor", ["score", A, "--show", "4"]),
        ("distinguish", ["counts", A, "--with", E, "--show", "4"]),
        ("compose", ["joint", A, C, "--minimal", "3"]),
        ("independence", ["joint", B, E, "--minimal", "3"]),
        ("blockers", ["gates", B, "--of", A]),
        ("separate, minimize", ["cut", A, B]),
        ("separate, with one kept", ["cut", A, B, "--keep", C]),
        ("exclude", ["respond", "--ban", B, *P, "--show", "4"]),
        ("excludeCombination", ["respond", "--bans", str(bans), *P, "--show", "4"]),
        ("restore", ["respond", "--ban", json.dumps({"any": [B, E]}), *P, "--show", "4"]),
        ("partition", ["respond", "--ban", B, "--ban", C, "--ban", E, *P, "--show", "4"]),
        ("refine", ["respond", "--ban", B, "--ban", C, "--ban", E, *P, "--class-of", A, "--candidates", "4", "--show", "4"]),
        ("coarsen", ["every", "address", "--depth", "2", "--in", "Cascade.State.Present", "--show", "3"]),
    ]
    for what, argv in calls:
        buf, t = io.StringIO(), time.time()
        try:
            with contextlib.redirect_stdout(buf), contextlib.redirect_stderr(buf):
                D.main(["--from", home, *argv])
            got = short(json.loads(buf.getvalue()))
        except SystemExit as e:
            got = {"refused_or_exit": str(e.code)[:300], "said": buf.getvalue()[:300]}
        except Exception as e:  # the head of whatever it said
            got = {"error": repr(e)[:300], "said": buf.getvalue()[:300]}
        print(json.dumps({"behaviour": what, "call": [a if a != str(bans) else "BANS.json" for a in argv], "secs": round(time.time() - t, 2), "answer": got}))


if __name__ == "__main__":
    main()
