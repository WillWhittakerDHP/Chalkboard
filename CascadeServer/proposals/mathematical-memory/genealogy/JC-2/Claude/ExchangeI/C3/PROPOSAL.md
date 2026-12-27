# Conventional improvements to Inquiry

**Verdict.** Literal duplication is nearly exhausted. The useful work is (1) one account of performing a strategy, (2) hypotheses that are too strong, (3) better homes. The line count hardly changes: my largest edit saves nine lines. Its gain is one lemma in place of nine separate inductions, in eight theorems.

## What Inquiry is here

Primitive data: a type of cases, a relation `R θ a` ("`a` is acceptable in case `θ`"), and an instrument `Model` with `read : E → X → Y` and `effect : E → X → X`. A case `θ` starts the instrument in state `s θ`. A strategy is the existing inductive `Tree E Y A`.

- `play M t x` returns tests with readings, the answer and the final state.
- `Solves M R s Γ t`: performing `t` in each case of `Γ` ends with a response acceptable for *that case*.
- `Solvable M R s B n Γ`: some strategy with tests from `B`, at most `n` on a branch, solves.

Because `s` is separate from the case, one definition covers tests that disturb and tests that do not. Instruments that do not disturb have `effect e x = x`.

Before Inquiry, and independent of it: sets and images (`Answer.Field` is `Set.image`), factoring, minimal members of families of sets (`Withdrawal.Core`), organizations. Withdrawal and warranted dates are separate subjects that supply cases and relations. I did not derive them.

**Maps.** `play_congr`: a relation between remaining strategies and states that makes readings agree and passes to the next position gives equal records and answers. `solves_comap_iff`: settling transfers along a map of cases that covers `Γ`.

**Operations**

| Operation | Law or boundary |
|---|---|
| Restriction | `Solvable.mono` |
| Sequence | `Solvable.seq`: `k` readings for `Q`, then `n` for `R` **from every state the first readings can leave**, give `n+k`. `naive_sequence_fails`: without that clause no number of readings suffices |
| Iteration | One step at a time (`solvable_succ_iff`); trees are finite on each branch; no unbounded iteration |
| Conjunction | Only as sequence into pairs of answers; no separate law |
| Alternatives | Through `R`; no operation on strategies |

## Done and measured

**A. One performance lemma, applied to edited copies of the real modules.** `Model.run` and `Model.asks` accept strategies with any answer type; `answer` moves beside them from `Choice.Transversal.DisturbedSequences`; `perform_congr` is added to `AdaptivePlans`. It replaces inductions in `Model.run_eq_of_read_final`, `run_eq_of_run_preset_eq`, `transcript_factors_joint`, `run_eq_of_asks_subset`, `run_eq_of_run_asks`, `settlesPresent_map_iff`, and, outside Inquiry, `LosingLinks.run_cut` and `Experiments.run_eq`.

- 17 files edited; 83 lines out, 74 in.
- All 103 affected modules recompile. Seven needed the answer type written in a statement or proof (`CorrectedCells`, `FirstTests`, `BooleanComparison`, `TripleLists`, `ConcealedReadings`, `ListPartitions`, `RecordedFirst`). That inference is the cost.
- No result is lost.

**B. The two settling theories meet** (new file, not a migration).
- `settleable_iff_solvable`: `Settling.Settleable` is `Solvable` for undisturbing tests; `settleable_add` follows from `Solvable.seq`.
- `adaptive_iff_exists_solves`: `AdaptivePlans.Model.adaptive` on `disagreements F q` is solving `q x = z`, given an answer type that is not empty.
- `exists_common_of_solves` extends `warrant_of_settles_inseparable` to disturbing tests; the old statement is recovered exactly.
- `experiments_no_common_response` extends `Experiments.not_adaptive_organization` from naming the organization to any demand on which two cases have no common response.

The bridge `settles_onHistories_iff` already existed. What is new is a definition that needs no passage through histories.

**C. Weaker hypotheses**

| Present | Change |
|---|---|
| `Resolution.partition_iff_overlapClosed` | `[Finite W]` becomes `Finitary I`, which partition questions always satisfy, so the statement is an equivalence over any set of situations. The old theorem is a corollary. `finIssue` shows the condition is needed |
| `MentionSome.cells_resolve_iff` | `[Finite W]` becomes `ObsComplete I Γ` |
| `Readings.exists_list_path` | Boolean readings become any finite type. It comes from `exists_finset_positions`, which should also serve `PastReach.exists_list_asks` (not checked) |

**D. Mathlib instead of bespoke arguments.** `Withdrawal.exists_ground_of_finset` and `exists_ground_of_finite` (18 lines without blanks) become 4 through `Set.Finite.exists_le_minimal`. `Observation.Resolves` is `Function.FactorsThrough` on the family, which reproves `resolves_iff_factor`.

**E. Census.** I compared statements and definitions up to bound names, universe levels, argument order and unfolding, over the 867 compiled corpus modules and the foundation modules loaded with them, not the whole corpus.
- 31 groups of theorems with the same statement, **none in Inquiry**. Examples: `Form.Pres.getD_in`/`CellGen.getD_eq'`, `Language.oriented_mono`/`sat_mono_of_oriented`, `JoinDependency.res_eq_iff`/`LocalHull.proj_eq_iff`.
- 17 Mathlib theorems restated by 20 corpus theorems, eight of them in `Answer.Field`. One is in Inquiry: `ChangeVersusRevision.revise_union`.

## Remaining work, by value for effort

1. Move `BoundedDisturbance.Tree` and `AdaptivePlans.Model` to `Inquiry/Strategy`. The tree sits above a real-analysis example in a file that imports all of Mathlib; 251 modules, itself included, need that file, and six others use its examples.
2. Adopt C and D. The statements that change have few users.
3. Write `IsLowerSet I` for the 41 spelled-out hypotheses `∀ s t, t ⊆ s → s ∈ I → t ∈ I`; they are equal by `rfl`.
4. Make `Answer.Field` lemmas aliases of `Set.image` lemmas; retire one of each census pair.
5. Restate `Settling.*` over `Solvable`. High value, high effort: 113 modules, itself included, need `Settleability`. Prototype `Remedies.SettleableFrom` first.
6. Lift `Type` to `Type*` in `Observation` and `Settling`.

**Considered and rejected:** merging `IsObstruction I` into `IsGround Iᶜ`. They differ by a double negation, so the merge exchanges definitions for rewriting at each use.

## Capabilities

- **Checked again here:** 11 (in part: strategies as objects, bounded readings), 18(b), 18(c) (in part: cases that experiments cannot separate).
- **Kept by unchanged declarations:** 1, 2, 4, 5, 6, 7, 8, 13, and 16 for the original and present values; 18(a). I changed no statement they rest on, but did not re-prove them. The clause of 18 requiring the old route to be absent is **not** met: my files import the old modules.
- **At risk under item 5:** 3 (relational readings are not a `Model`) and access that changes with readings.
- **Unexamined:** 9, 10, 12, 14, 15, 17, 18(d).

## Generation, resistance, failure

It should generate lower bounds for disturbing tests from any relation the tests preserve. Noisy and relational tests should resist: `play` returns one record. If the relation in `play_congr` is not required to pass to the next state, `run_cut` should fail; if `Solvable.seq` quantifies only over the initial state, it does fail.

**Cannot supply:** the readings of an unperformed test after a disturbing one as part of a record. It can only be asked about as a property of the case.

**Prediction, not examined.** `Settling.Remedies.SettleableFrom` (access that changes with readings) is `Solvable` for an instrument whose state is the pair of case and access state, with a forbidden test reading a constant and changing nothing, for families with a common access state and a nonempty response type. A family settleable in one sense at allowance `n` and not in the other refutes it.

**Next problem.** State `Solvable.seq` and `exists_common_of_solves` for relational readings, where `effect` and `read` are one relation, and find what replaces "same record, same answer".
