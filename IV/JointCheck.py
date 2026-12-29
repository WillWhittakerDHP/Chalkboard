"""Recover the two checked candidate modules and report the exact changes, read only.

Use python3 -IB IV/JointCheck.py from the evidence checkout. The output
is a unified diff. Use it only on a disposable copy for independent review.
"""
from difflib import unified_diff
from hashlib import sha256
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
report = json.loads((root / 'IV/JointMax.json').read_text())
lean = (root / report['candidate']).read_text()
reach, rest = lean.split('\n-- Second candidate module\n')
sets, _ = rest.split('\n-- Recovery checks only\n')
sets = 'import CascadeMemory.State.Present.JointReach\n' + sets
expected = {row['path']: row['sha256'] for row in report['modules']}
out = []
for name, trial in [('JointReach', reach), ('JointSets', sets)]:
    path = 'CascadeMemory/State/Present/'+name+'.lean'
    original = (root / path).read_text()
    if sha256(original.encode()).hexdigest() != report['original'][path]:
        raise SystemExit('Different original source in ' + path)
    if sha256(trial.encode()).hexdigest() != expected[path]:
        raise SystemExit('Different candidate in ' + path)
    out.extend(unified_diff(original.splitlines(True), trial.splitlines(True), 'a/'+path, 'b/'+path))
print(''.join(out), end='')
