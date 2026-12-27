"""Whether a text names something there is: the one rule for a hypothesis, a name or a reference that somebody files
and somebody else reads (reviews, first readings, the case bank).

    declaration   a declaration of the served corpus
    reference     a declaration, a commission number, a full commit that the server's copy of the repository
                  holds, or a path of its main branch
    hypothesis    a declaration, or text that stands in a statement being judged: a binder's name, its type, or any
                  other whole piece of the statement as Lean prints it, or of the definitions it is stated with

Each is looked up in the mathematics, never judged by its wording. The rule is asked when a text is written and again
when it is read, so a stored text that names nothing now is withheld; a hypothesis is of the statement judged, so one
that was looked up when it was filed keeps the `mark` of that. What a case says of its situation or a
claim of its meaning is not of these kinds: whether such a text is faithful is a reader's judgment.
"""
from __future__ import annotations

import hashlib
import json
import re

from . import core as C, research as R

COMMIT = re.compile(r"[0-9a-f]{40}")
WORD = r"[\w.'!?✝]"                                       # what a Lean name is made of


def declaration(v, f):
    return isinstance(v, str) and f.get(v) is not None


def mark(*filed):
    """Kept with texts that were looked up in the statements judged: they are what they were then, whatever has been
    renamed or restated since."""
    return hashlib.sha256(json.dumps(filed, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


def _mirror(*args):
    try:
        return C.git("mirror", "-c", f"safe.directory={C.MIRROR}", *args, bare_dir=C.MIRROR, check=False) if C.MIRROR.is_dir() else ""
    except (ValueError, OSError):                          # what no command can be given names nothing
        return ""


def path(v):
    return isinstance(v, str) and _mirror("ls-tree", "-z", "--name-only", "refs/heads/main", "--", v).rstrip("\0") == v != ""


def commit(v):
    """A full commit the server holds. A string of the right form names nothing until it is found."""
    return isinstance(v, str) and bool(COMMIT.fullmatch(v)) and _mirror("cat-file", "-t", v).strip() == "commit"


def reference(v, f):
    return isinstance(v, str) and (declaration(v, f) or R.is_commission_number(v) or commit(v) or path(v))


def printed(row):
    """A declaration as Lean prints it: its signature, a short definition's body, and its fields or constructors."""
    out = row.get("sig") or row["name"]
    if row.get("value"):
        out += " :=\n  " + row["value"].replace("\n", "\n  ")
    return out + "".join("\n  | " + p.replace("\n", "\n    ") for p in row.get("parts") or ())


def statements(names, f):
    """These declarations and what each is stated with, as Lean prints them."""
    return [printed(f.get(x)) for n in names if f.get(n) for x in (n, *f.stated_with(n)) if f.get(x)]


OPENS, SHUTS = "([{⦃⟨", ")]}⦄⟩"


def binders(row):
    """The binders a statement is printed with, in order: [(bracket, name, type)], and what follows them."""
    s = re.sub(r"\.\{[^}]*\}", "", " ".join((row.get("sig") or "").split()), count=1)
    out, depth, start = [], 0, 0
    for i, c in enumerate(s):
        if c in OPENS:
            depth, start = depth + 1, i if depth == 0 else start
        elif c in SHUTS:
            depth -= 1
            if depth == 0:
                names, colon, kind = s[start + 1:i].partition(" : ")
                out += [(s[start], n, kind) for n in names.split()] if colon and not re.search(r"[(\[{∀∃,]", names) else [(s[start], None, s[start + 1:i])]
        elif c == ":" and depth == 0:
            return out, s[i + 1:].strip()
    return out, ""


def not_mentioned(row, premises):
    """The hypotheses of a statement that none of these premises names or states: its proposition binders by Lean's own
    reading (`binders` of the facts), as printed. A premise mentions one by its name, its type, the declaration that is its
    type, or a piece of its type of more than one word. None without that reading; where print and reading do not agree, that is said."""
    shown, _ = binders(row)
    flags = row.get("binders")
    if flags is None:
        return None
    if len(flags) < len(shown) or any((b == "[") != (k == "c") for (b, _, _), (k, _) in zip(shown, flags)):
        return ["(its hypotheses could not be read here: compare the statement)"]
    said = [" ".join(p.split()) for p in premises if isinstance(p, str)]

    def named(name, kind):
        head = kind.split(" ")[0]
        return any(p in (name, kind) or p.rsplit(".", 1)[-1] == head.rsplit(".", 1)[-1] or " " in p and p in kind for p in said)
    out = [f"{n} : {t}" if n else t for (b, n, t), (k, prop) in zip(shown, flags) if prop and k != "c" and not named(n, t)]
    later = sum(1 for k, prop in flags[len(shown):] if prop and k != "c")
    return out + ([f"{later} more after its colon"] if later and not any(" " in p and p in binders(row)[1] for p in said) else [])


def hypothesis(v, f, texts):
    if declaration(v, f):
        return True
    v = " ".join(v.split()) if isinstance(v, str) else ""
    if not v:
        return False
    piece = re.compile((rf"(?<!{WORD})" if re.match(WORD, v[0]) else "") + re.escape(v) + (rf"(?!{WORD})" if re.match(WORD, v[-1]) else ""))
    return any(piece.search(" ".join(t.split())) for t in texts)
