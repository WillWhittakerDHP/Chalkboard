"""A page's totals include unseen leads. Reading that page must preserve them for the next call."""
import json
import sys
import tempfile
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "gateway"))
from cascade_gateway import leads as LE  # noqa: E402

who = ("CE-99", "architect-1")
rows = [("family", -n, f"key{n}", f"lead {n}", [], []) for n in range(LE.SHOWN + 4)]
with tempfile.TemporaryDirectory() as directory, patch.object(LE, "ROOT", Path(directory)), \
        patch.object(LE, "_rows", return_value=rows), patch.object(LE.ED, "stamp", return_value={}):
    LE.assign(*who, "", None, False)
    path = LE._file(*who)
    first = LE.with_first_call(*who)
    assert first["leads"] == [r[3] for r in rows[:LE.SHOWN]]
    assert first["found"]["family"].startswith(f"{len(rows)} ")
    assert json.loads(path.read_text())["told"] == [r[2] for r in rows[:LE.SHOWN]]
    assert LE.with_first_call(*who) is None
    before = path.read_bytes()
    assert LE.give(*who, kind="family")["family"] == [r[3] for r in rows]
    assert path.read_bytes() == before
    assert LE.give(*who)["leads"] == [r[3] for r in rows[LE.SHOWN:]]
    assert json.loads(path.read_text())["told"] == [r[2] for r in rows]
    assert "unchanged" in LE.give(*who)
print("PASS first delivery, count, kind lookup, remaining leads and deduplication")
