# C1. Recovering the existing structure

*Status words: **proved** = in `Main.lean`; **dependency** = counted in `GRAPH/decls.jsonl`; **argued** = not checked.*

## What Inquiry is

Most of static Inquiry is one construction, already present in three places under different names: **premises admit a family of situations, and a response is warranted when it is acceptable throughout that family.** In existing terms: `Support.fam base prem S`, `Organization.Incidence.up R`, `Withdrawal.Warrants` / `Resolving`.

The missing remark is where tests fit. At a situation `x`, test `i` supplies the premise "the situation gives the outcome that `x` gives" (`facts t x i`). Then

> `Choice.Transversal.jointCell t J Γ x = Support.fam Γ (facts t x) J`, by `rfl` (**proved**).

So a report is a premise fixed in advance; a test is a premise whose content depends on the actual situation. No declaration directly uses both `jointCell` and `fam`, or either notion of certificate and `Grounds`, or `warranted` and `Grounds` (**dependency**). The nearest existing bridge, `constantSupport_iff`, takes *obstructions* as situations and needs `ObsComplete`; this one takes the situations themselves and needs nothing.

**Primitive data.** Situations `X`; acceptability `R : X → Y → Prop`; premises `P → X → Prop`; for tests, `t : ι → X → O`. Separately: which entry rests on which (`rests`), and the effects of tests.
**Maps.** `S ↦ fam base prem S` reverses inclusion and turns union into successive restriction (`fam_union`). `S ∈ Resolving R base prem` is upward closed, so `Withdrawal.Core` applies.

**Before Inquiry:** minimal members of upper sets (`Withdrawal.Core`), the incidence polarity (`up`), reaching a target in a choice system, strategies as trees.
**Independent:** `Inquiry.Acceptance` (grants and duties: 48 of its 50 theorems reach none of issue, `Resolves`, `fam`, `up`, `IsGround`, tree, test model, `warranted`, `settles`, core input; I read its definitions only); dependence among entries; allowances; chances.

## What the reading proves

1. **Batteries.** A battery is sufficient iff at every situation its facts resolve the demand (`Iff.rfl`). Hence it survives losing tests `L` iff at every situation some ground avoids `L` (`sufficient_sdiff_iff`).
2. **Certificates are finite grounds.** Both `LocallyCertified` definitions, developed separately, say "a finite ground at every situation" (`locallyCertified_iff_ground`, `tree_locallyCertified_iff_ground`).
3. **Exact boundary: consistency.** A stock of premises is a cell of tests iff it admits a situation (`exists_jointCell_iff`). On a consistent stock, losing tests and withdrawing reports have the same grounds (`grounds_eq_of_consistent`). An inconsistent stock resolves everything; no test does that.
4. **Strategies.** A tree settles `Γ` iff at each situation the facts on its branch warrant its response (`settles_iff_warrants`), so each branch contains a ground. Capability 18(b) becomes a premise fact: tests that cannot tell a group apart supply premises that exclude nothing in it (`no_strategy_on_inseparable`).
5. **Records of disturbing tests** are facts about the original situation, by the existing `hist`. New consequence: which entries of a record may be lost (`record_loss_iff`). Losing a report is not omitting the test (`lost_report_not_omitted_test`).
6. **Pairs.** `separates`, and so `Model.fixed` and `Model.adaptive`, reach exactly the pairwise witnessed downward-closed questions (`exists_pairs_iff`); the triangle `Tri` is outside.
7. **Same condition, other words.** `warranted H C = up C H` (`rfl`); `needed` = dates all of whose grounds the withdrawal meets (`mem_needed_iff`, for `MinComplete` stocks); `Menus…Sufficient` = each class resolves (`Iff.rfl`); `ExtDet` = `Rel.AllResolve` with every situation admitted; `AllResolve` = each outcome, as a premise, resolves.
8. **Outside users.** `Organization.Guarantees.Certifies` and `Matching.Pooling.Warranted` obtain the survival law (`certifies_survives_iff`, `matching_warranted_survives_iff`), for finite stocks.

**Vocabulary and argument.** `StrategyTraps.forall_not_wins_iff`, stated among disturbing tests, mentions no question, issue or effect; Settling uses it unchanged. `exists_list_of_never_lost` is about lists and finite sets. In `RestrictionFutures`, 21 of 112 theorems reach `IsGround`, applied to the complement of the issue (**dependency**). These belong before Inquiry.

## Operations

| | law | boundary |
|---|---|---|
| conjunction | intersection of resolving sets (`resolving_and`) | fails for performed disturbing courses (`OneShot.conjunction_fails`) |
| alternatives | union (`resolving_or`) | a ground of one response need not be a minimal resolving set (existing `LabelLoss.ground_b`) |
| restriction | `fam_union`; resolution persists | none for a fixed question |
| sequence | existing `settleable_add`; `hist` for disturbance | the target must not move (below) |
| iteration | existing least fixed point (`SettlingAsReach`) | grounds everywhere, no strategy (`grounds_without_strategy`) |

## Where interpretation runs out

* **The question moves.** After a fixed list, a question about the present is one about the original pulled back along that list (`settlesPresent_preset_iff`), but no single original question serves all lists (`no_single_original_question`). `SettleableFrom` has a fixed target, so as it stands it does not state present questions (**argued**).
* **Choice is evidence.** A settling strategy can lose a report so that the remaining facts warrant the answer nowhere, while *which test came next* still tells it (`choice_is_evidence`). Branch facts are less than the adaptive record. Hence law 1 must not be extended to strategies.
* **Dependence.** Two inquiries agree on every resolving set and differ after one withdrawal (`grounds_do_not_fix_dependence`; existing `Copy.dependence_is_retained`). Given `rests`, the law returns with the dependents added to the loss (`withdraw_resolves_iff`).

The first two need a definition, which this line may not add.

## Existing declarations

Nothing is changed. If a later line merges:

* `jointCell`, `Transversal.Sufficient` → `fam`, `Resolving`. Loss: the short name.
* `Tree.LocallyCertified`, `Compactness.LocallyCertified` → finite grounds. Cost: the first is universe-polymorphic; `Withdrawal` is in `Type`.
* `WarrantedDates.warranted`, `needed` → `up` and `dies_iff`. Same universe cost; order-convexity and horizons stay, being about dates.
* `StableDescent.ExtDet` → `Rel.AllResolve`. No loss.
* `AdaptivePlans.Pairs`: keep, with its reach stated.
* `Acceptance`: do not absorb.

## Capabilities

Since nothing is removed, all existing proofs stay. What this account itself reaches:

* **Explained here:** 1, 3 (single relational reading), 6, 9, 10, 13 (persistence), 14 (dependence and surviving support), 17 (fixed date).
* **Partly:** 2 ("nothing possible" only), 4, 5 and 18(a) (existing proofs cited), 11 (correctness, not bounds), 16 (original and present, not the unperformed reading), 18(b) (derived, but the old modules were imported, so the test "old route absent" is not met).
* **At risk if this were taken as the whole theory:** 8, because grounds do not see choice; 11 for bounds.
* **Unexamined:** 7, 12, 15, 18(c), 18(d).

## Generation, resistance, failure

It should generate loss-tolerance laws wherever something is concluded from readings. Allowances, chances and moving targets should resist. Weakening should break it thus: without `MinComplete`, survival by grounds fails (existing `minComplete_iff_survives`); without consistency, reports stop being tests; without fixed effects, records stop being facts about one original.

**Cannot supply:** the strategy itself. Finite grounds at every number do not yield a terminating procedure (`grounds_without_strategy`).

## Prediction, not examined

Settling *without any error* under noisy tests depends only on which outcomes have positive chance: for nonnegative kernels with rows summing to one, `Tree.error R K σ` vanishes on `Γ` iff along every transcript the response is warranted by the premises "the situation can give this outcome". `exists_error_pos` should follow. One kernel and tree violating either direction refutes it.

## Next problem

Give one notion of record that contains the readings, the tests chosen and the course, against which the *question* may vary, and find the survival law for it. It must return `sufficient_sdiff_iff` for fixed lists and explain `choice_is_evidence`.
