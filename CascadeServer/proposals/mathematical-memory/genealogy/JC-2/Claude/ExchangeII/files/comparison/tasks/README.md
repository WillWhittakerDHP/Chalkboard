# Proving tasks

`T01.lean` to `T20.lean` each end with one statement, `theorem goal ... := by sorry`. The order carries no meaning. Some of the statements may be false.

For each file, do one of these:

- **Prove it.** Replace `sorry` with a proof. Keep the statement and the definitions above it exactly as they are. You may add lemmas before `goal` and further imports.
- **Refute it.** Leave `goal` as it is and add `theorem refuted : ¬ ∀ (all the variables and hypotheses of goal), (its conclusion) := ...` with a proof that does not use `goal`.
- **Leave it.** Say what you tried and where it stopped.

What you may use: Mathlib, the adopted foundation, and the modules in the reader view. Say which existing results your proof rests on. No `sorry`, no new axioms, no `native_decide`.

Work on a copy outside this folder. To check a file:

    /tmp/claude-0/s/285422884652/scratchpad/bin/leanv YOURCOPY.lean

Add `#print axioms Task.goal` (or `Task.refuted`) at the end; only `propext`, `Classical.choice` and `Quot.sound` should appear. Run at most two Lean processes at once.

Definitions in the files have neutral names, and two files may share definitions. The names are not a hint.
