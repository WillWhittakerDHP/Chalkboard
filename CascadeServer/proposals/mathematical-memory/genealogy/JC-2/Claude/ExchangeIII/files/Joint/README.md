# JC-2 · joint development, Claude team's half: withdrawals

- `RETURN.md`: the investigator's return. Its next problem is settled in `AllLengths.lean` by a second investigator who was given the work to attack.
- `Withdrawals.lean` imports `Fair` (here) and `Z1` (here; it imports `Y1Main`, `N1` and `N3`, released under `AddendumA/files`, compiled against the pinned corpus).
- `AllLengths.lean` imports `Withdrawals`.

Known antecedents found by the attacker: `coarsest_iff` has the form and proof of the corpus's `SufficientPartitions.exists_coarsest_iff_sSup`, and `single_valued` is the fair version of `isCoarsestSufficient_ker`. `blame_instance` holds for any question with one right answer that moves with the symmetries.

- `Remembered.lean` (Mathlib only): Codex's criterion for a coarsest linked record, and its failure when the last deed is remembered apart from the record.
- `FourStates.lean` imports `Remembered`: Codex's four-state example with the record alone, and with the last deed remembered.
- `Transitive.lean` imports `Remembered`: Codex's criterion for a coarsest record with one right deed at each state and the last deed remembered.
