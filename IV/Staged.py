"""Check the two optional, pinned copies in IV and park them outside evidence.

Obtain CascadeMemory/consolidation/dependencies.py at 31d682b9b9aa411888e410d7c1677bcd493b36d9
as IV/target.py, and incidence.py at b6376591437f38917c3051c63404fa0b8e3e8ecd as IV/incidence.py.
No arguments checks the two files. --park moves those exact copies to .work,
and --restore restores them in a workspace supporting Python file moves.
"""
from pathlib import Path
import argparse, hashlib

def main():
    p = argparse.ArgumentParser(description=__doc__)
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--park',action='store_true')
    mode.add_argument('--restore',action='store_true')
    args = p.parse_args()
    iv = Path(__file__).resolve().parent
    storage = iv.parent/'.work'/'iv6-candidates'
    source, dest = (storage,iv) if args.restore else (iv,storage)
    moving = args.park or args.restore
    expected = {
        "target.py": "49e28a3840ef665be6608fd9d32444d3f0702d321f848dd1be3033876fdc8135",
        "incidence.py": "dda007d0efcde44cbf925bea53d461f0266b047d25b4f9c09f1c291393997ad5"
    }
    for name,sha in expected.items():
        path = source/name
        if path.is_symlink() or hashlib.sha256(path.read_bytes()).hexdigest()!=sha:
            raise SystemExit('not the expected copy: '+name)
        if moving and ((dest/name).exists() or (dest/name).is_symlink()):
            raise SystemExit('destination occupied: '+name)
        print(name,sha)
    if moving:
        dest.mkdir(parents=True,exist_ok=True)
        for name in expected:
            (source/name).rename(dest/name)
            print('moved',name)

if __name__=='__main__':
    main()
