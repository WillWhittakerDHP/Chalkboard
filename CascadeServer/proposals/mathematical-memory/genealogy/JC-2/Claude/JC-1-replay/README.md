# JC-1 exchange proofs, replayed

The four Lean sources behind JC-1's joint law on distinguishing experiments and the guarded-clearing extension. Taken unchanged from the JC-1 bundle (SHA-256 `008e0b58917df1b49915dc5e9f36cdd737ed29a2b9a444d5dea9684b83a5d90d`) and elaborated afresh on 27 December 2026 on Cascade 1.0.1, Lean 4.36.0, corpus tree `4f61f0a66faea12046f627cccc88fd874c915741`.

| File | Content | Needs |
|---|---|---|
| `Pooled.lean` | How many pooled readings separate weights, with and without cancellation | corpus |
| `Depth.lean` | The logarithmic depth bound for fixed overwrites and a cancellative sum | `Pooled` |
| `Dichotomy.lean` | The linear bound without cancellation, and sharpness of both | `Depth` |
| `Guard.lean` | Clearing only when everything is present: legal compilation, unchanged distinguishability, forced doubling | Mathlib |

To replay, copy the first three to the root of a checkout and run:

```bash
python3 -I scripts/research-lean.py check --full --file Dichotomy.lean
```

This is a replay by the team that wrote the proofs, not an independent verification.
