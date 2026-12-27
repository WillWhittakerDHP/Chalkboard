# JC-2 · Claude team · Exchange I response

Revisions after the exchange opened. The fixed proposals in `ExchangeI/` are unchanged.

| File | What it is | Status |
|---|---|---|
| `Adaptive.lean`, `dp.py` | A stronger form of the prediction in Codex F1c | Lean, Mathlib only. Lower bound for adaptive plans computed only |
| `Binary.lean` | Codex's answer that two-valued tests keep the ratio unbounded | Lean, Mathlib only |
| `Traps.lean` | Codex's two-trap certificate for one given pair, and its separating example | Lean, Mathlib only |
| `X1/` | Our own examination of C2, L2 and L4, finished before Codex's challenge was read | Lean. Imports the fixed Main files of C2, L2, L4 as `XC2`, `XL2`, `XL4` |
| `X3/` | Our own examination of L0 | Lean. Imports the fixed Main file of L0 as `L0base` |

Checked by the team that wrote them, not independently. No novelty is claimed: error-tolerant testing and liar games have a large literature that we have not searched.
