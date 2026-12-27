# Reduction: a parent for strategies, justifications and traps

**Claim.** A test strategy, a chain of justifications, a forced move, an entailment between unions of names and a grounded status are one construction. The corpus proves its failure theorem separately in at least six modules. Stated once, it also yields two laws those modules lack: when goals can be settled *together*, and when a choice between goals can be made *in advance*.

## The construction

- **Data.** A type `S` of positions and `R s U`: "to settle `s` it is enough to settle all of `U`".
- **`Cov R G s`.** Finitely deep use of `R` brings `s` into the goal `G`.

**Inquiry on this account.** Positions are states of information (sets of cases, or sets of original/present pairs). A question is the set of positions that resolve it, closed under smaller positions. A test reduces a position to its outcomes. A strategy is a tree witnessing `Cov`. Accepting and withdrawing change `G` or `R`.

**Before Inquiry:** Reduction, which mentions no case, reading or answer. **Independent of it:** what resolves a question (`mentionSome`, `partIssue`), minimal members of families (`Withdrawal.Core`), future equivalence (`EntryLedger.Fut`, `SameFuture`), and counting.

**Maps.** A relation matching goals and reductions carries `Cov` across (`Cov.map`, composable as relations compose). A map matching reductions both ways gives equality (`cov_preimage_iff`).

## Laws (`Reduction.lean`, Mathlib only)

| Operation | Law or boundary |
|---|---|
| Sequence, iteration | Always (`Cov.trans`). Nothing more holds in general: every closure operator arises (`exists_cl_eq`). |
| Conjunction | Two lower goals can always be settled together **iff** `R` is `Local`: each reduction of `s` can be carried out at every `t ≤ s` without leaving what lies below `t` (`conjunction_iff`). |
| Alternatives | A choice between goals can be made in advance **iff** each reduction follows from one of its members (`alternatives_iff`). |
| Restriction | `Persistent` reductions pass to smaller positions (`cov_withDown_iff`). |
| Failure | The unsettled positions are the greatest trap (`isGreatest_trap`). A position settled into `G` from outside has a last position outside (`Cov.exists_last`). |
| Withdrawal | If reductions are finitary, what survives losing goals is read off the minimal goal sets (`cov_diff_iff_minimal`). |

`conjunction_iff` and `alternatives_iff` use no axioms.

## Evidence

`Check.lean` confirms that these have exactly the corpus statements, and lists the corpus theorems each proof uses (only the unfolding lemmas `ask_iff` and `preset_cons_iff`, plus generated ones):

- `Justification.isGreatest_not_derives`
- `AdaptivePlans.Model.no_adaptive_iff`, `no_fixed_iff`, `last_choice`
- `StrategyTraps.forall_not_wins_iff`
- `ChoiceSystem.Predecessor.notMem_lfp_toward_iff`, `mem_lfp_toward_finite`
- `Organization.Containment.isGreatest_not_coverDerives`
- `Ground.Signals.grounded_iff_derivable`

New statements (I found no counterpart, but did not search exhaustively):

- **`settled_pair`**: with tests that leave the case alone, two separately settleable questions are settleable together, for any tests and outcomes. The version with allowances already follows from `settleable_add`.
- **`adaptive_pair`, `oneShot_no_pair`, `oneShot_not_local`**: for questions about the original state this holds when tracking is `Local`. It fails for two bits when reading either erases both.
- **`environments_meet_iff`**: any two environments deriving a node share a deriving part, for every node, iff no justification does any work. So alternative support and destructive testing are both failures of conjunction, though under different orders.
- **`in_diff_iff_minimal`**: the minimal-environment criterion for any environment, given finite antecedents. The corpus version assumes a finite environment instead, so neither implies the other.
- **`coverDerives_meet_iff`**: when what two right sides entail is entailed by the names below both.
- **`pools_alternatives`**: fixed lists can always choose in advance.

## Cost

- **Adapters:** ten bridge equivalences and two trap translations. A bridge is about as long as one proof it replaces, so a module gains only when it uses two or more laws.
- **Assumptions:** none added to the nine recovered statements.
- **Choice:** turning `Cov` into a tree chooses a branch per outcome (three bridges). That an unsettled position lies in a trap uses excluded middle. That a trap defeats every strategy uses neither.

## Changes proposed

| Existing | Change | Loss |
|---|---|---|
| `Justification.Derives`, `JointReach.Reach`, `Containment.CoverDerives`, `Signals.Derivable` | Become instances of `Cov` | Named constructors; `CoverDerives` needs `withDown` |
| `StrategyTraps.forall_not_wins_iff`, `exists_wins_iff`, `wins_of_simulation` | First recovered; the others expected from `Cov` and `Cov.map`, unchecked | `wins_of_simulation` keeps the same tree; `Cov.map` gives only existence |
| `AdaptivePlans` trap theorems | Corollaries | None |
| `FiniteReasons.reach`, `toward` | Keep as the operator form (`mem_reach_iff_cov`) | None |

`FiniteReasons.reach` was already this closure for monotone operators, with finite reasons (`compact_reach`). What was missing was its use by the modules above, and the conjunction and alternatives laws.

## Parents that failed

1. **"Local tests need no choice as they go."** Refuted by `local_not_fixed`, using the corpus's `IndexThenTest`.
2. **The closure as the whole theory of strategies.** `steps_not_determined`: two systems settle the same positions into every goal, one needing `n` steps and the other one.
3. **One parent for grounded and determined statuses.** `Signals.grounded_iff_determined` compares least and greatest fixed points of a monotone reaction; `Cov` supplies only the grounded side.
4. **Future equivalence as a new parent.** Rejected on reading: `EntryLedger.Fut` already plays that part.

## Capabilities

- **Partly met:** 8 (example with infinitely many undisturbing tests only), 14 (survival criterion, not re-admission), 16 (criterion for the original value by strategies, not the three-way example), 18(b) (`not_settled_of_unsplit`, still on the old definitions).
- **At risk:** 9, since `exists_within_iff` gives a bound only for finitary reductions and I built no example of the gap; 11 and 12, since `Cov` forgets counts and computes nothing, so trees must stay as data.
- **Unexamined:** 1–7, 10, 13, 15, 17, 18(a), (c), (d).

## Tests of the proposal

- **Should generate:** failure theorems for any inductively defined "can be established", and joint settling wherever tests only refine.
- **Should resist it:** counts, probabilities, present-state questions under disturbance, revision that is not monotone.
- **Should fail when weakened:** without refinement, conjunction (`oneShot_not_local`); without finitary reductions, minimal goal sets (the corpus's `no_minimal_environment`).
- **Cannot supply:** the number of readings.

**Prediction, not examined.** In `Organization.Occupancy.LosingLinks.probing`, with two incomparable states and only link-losing tests, there are two questions about the original organization that strategies settle separately and none settles together. A proof that every separately settleable pair there is jointly settleable would refute it.

**Next problem.** `Local` is exact for *all* pairs of lower goals. Find the condition for a *given* pair, and a version of `Cov` carrying cost for which conjunction adds costs and sequence composes them.

## Checking

`leanv Main.lean` checks the core and most users. `MoreUsers.lean` and `Check.lean` need `EXTRA=<this directory>/ov`, because the shared build lacks `AcceptedCovers` and `Signals.Derivability`; I compiled those two and `PointUpsets` unchanged.
