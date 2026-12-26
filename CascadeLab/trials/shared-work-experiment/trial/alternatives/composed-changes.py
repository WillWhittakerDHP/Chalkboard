KIND = 'composed-changes'
import json, os, subprocess
from pathlib import Path


def make(initial, limits):
    return [initial, []]


def apply(state, op):
    return [state[0], state[1] + [op]]


def observe(state, query):
    """The package keeps the state: this replays the requests so far in one process of it."""
    p = subprocess.run(["node", str(Path(os.environ["TRIAL_SOURCE"]) / "serve.mjs")], capture_output=True, text=True, check=True,
                       input=json.dumps({"kind": KIND, "initial": state[0], "ops": state[1], "query": query}))
    v = json.loads(p.stdout)[-1]
    return {"kind": "exclusion", "value": "no settlement"} if "refused" in v else {"kind": "determination", "value": v}
