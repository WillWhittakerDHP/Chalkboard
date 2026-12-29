"""Derive the isolated remedy from the unmodified private copy. No repository operations."""
from pathlib import Path
import difflib
root=Path(__file__).resolve().parent
gw=Path("gateway/cascade_gateway")
patch=[]
def edit(name,replacements):
    sub=gw/name
    original=(root/"CascadeServer"/sub).read_text()
    new=original
    for old, replacement in replacements:
        assert new.count(old)==1,old
        new=new.replace(old,replacement)
    (root/"remedy/CascadeServer"/sub).write_text(new)
    patch.extend(difflib.unified_diff(original.splitlines(True),new.splitlines(True),fromfile=str(Path("CascadeServer")/sub),tofile=str(Path("remedy/CascadeServer")/sub)))
edit('questions.py',[
('''def last_edition():
    """The served corpus against the last adopted edition, compactly; None when no comparison was made of it."""
    d, doc = ED.served()
    got = _read(d / "comparison/edition.json") if d else None''',
'''def edition_comparison():
    d, _ = ED.served()
    return _read(d / "comparison/edition.json") if d else None


def last_edition():
    """The served corpus against the last adopted edition, compactly; None when no comparison was made of it."""
    return edition_summary(edition_comparison())


def edition_summary(got):'''),
('''    return {"edition": got.get("edition"), "revision": got.get("revision"), "current": ED.stamp().get("current"),''',
'''    stamp = ED.stamp()
    return {"edition": got.get("edition"), "revision": stamp.get("revision") or got.get("revision"), "current": stamp.get("current"),''')])
edit('identity.py',[
('    since = Q.last_edition()', '''    return _prospective(Q.last_edition())


def _prospective(since):'''),
('    head, (f, why) = prospective(), F.load()', '''    against = Q.edition_comparison()
    head, (f, why) = _prospective(Q.edition_summary(against)), F.load()'''),
('''    d, _ = ED.served()
    against = (ED._read(d / "comparison/edition.json") if d else None) or {}
''','')])
(root/'remedy.diff').write_text(''.join(patch))
