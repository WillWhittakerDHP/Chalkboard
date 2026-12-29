"""Use the checkout's implementation, or stage the pinned candidate here as target.py.

For the original evidence use CascadeMemory/consolidation/dependencies.py from
06f26410ac9ebec623c3a6e2ea832fde40f98e29 for probe.py and the fixed CLI.
The pre-repair specimen for iv_live.py is 4e98e1ce16f0aef4629942751557b849e2b6a999.
Put the selected file beside this loader as target.py in a disposable checkout.
No code is fetched at execution. The scripts print the served identity.
"""
from pathlib import Path
import sys
if Path(__file__).with_name('target.py').is_file():
    import target as reader
else:
    import dependencies as reader

def __getattr__(name):
    return getattr(reader, name)
