"""dependencies.py on the served edition with the arguments given, printed.  Scratch for JC-3.4; not for main."""
import pathlib, runpy, sys
home = pathlib.Path(__file__).resolve().parent.parent / "CascadeMemory/consolidation"
sys.path.insert(0, str(home))
sys.argv = [str(home / "dependencies.py"), "--from", "edition", *sys.argv[1:]]
runpy.run_path(str(home / "dependencies.py"), run_name="__main__")
