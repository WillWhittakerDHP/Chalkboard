# Distinctions first

## Order of construction

**Stage 1** (`B2Tell`, `B2Change`; Mathlib only) has two primitives.

1. *Telling apart*: a relation on situations. A question is a relation of the same kind, read as a demand. This permits pooling sources, the remainder left by one source for the next, readings with several outcomes or none, choosing among sources, and greedy choice.
2. *Change*: tests report and act. This permits present questions, demands made for all later time, and adaptive plans. One theorem, `list_of_pairs`, does most of the work: for finitely many situations closed under the tests, and any demand that no test revives, handling each pair by some list gives one list for all.

**Limit.** A condition on states is a demand iff it is decided on pairs (`demand_iff_pairs`). "Name one of three that is not the case" is not (`triple_not_demand`).

**Not statable in stage 1** (13 theorems): `allBut_kWitnessed_iff`, `settleableOn_of_recurs`, `exists_report_zero_iff_cover`, `residue_le_iff`, `residue_eq_zero_iff`, `settleable_iff_no_obstruction`, `resolves_iff_hits`, `forall_not_settleableFrom_iff`, `restrictions_decided_iff`, `perResponse_eq_obstruction`, `hull_does_not_update`, `mentionSome_down`, `settleable_iff_exists_splitOnRoute`. Also the definitions `Issue` and `mentionSome` in general. Only their cases with one right answer survive there.

**Stage 2** (`B2Group`) adds one primitive: a demand may name a *group* of any size that must not stay together. A test breaks a group by splitting it; a ground breaks it by excluding a member. Success of a plan means that each demanded group is broken on its way.

**Is this least?** Pairs are groups of two, and no bound on size suffices (`allBut_arity`); nor do finite groups (`bound_not_finite`). I did not prove minimality among all possible primitives.

**Still a rival?** Not in what can be settled. Upward closed group demands are exactly those given by some relation "acceptable in" (`upper_iff_answers`), so stage 2 is a theory of acceptable answers in other words. It differs in method, since plans, budgets, waiting, failure and grounds are treated without naming an answer. It also records less: which answers were on offer is lost (`names_lost`). Names return through one adapter (`right_iff_can`).

## What it explains better

- The items on pairs, cells, residual readings and silence are algebra of one relation.
- The forgetting theorem and the two theorems on lasting answers are one theorem, which holds for arbitrary kept demands.
- Tests and grounds act on the same object, a group, so they combine (`survives`).

## Results

All 50 theorems are recovered with their exact types (`B2Check`). `reach` reports no sample theorem and no other Cascade theorem for each. Five definitions have proved equivalents. `lasting` and `Issue` are partial. `Dom`, `Fld` and `Selection` are kept as originals; `Fld` is never needed.

Seven items proved with stage 2 plans or groups concern only pair demands (marked in the ledger). A stage 1 proof should exist through `sat_pairs`; I did not write one.

I would not introduce 22 of the 60 today: most restate a definition.

**Lost or changed.** No theorem is lost. States of information that are not downward closed cannot be stated in either stage.

## Cost

- *Hypotheses added to theorems*: none. The definition adapters `mem_part` and `mem_lasting` need an answer to exist or a nonempty state.
- *Choice*: classical logic throughout; 49 of the 50 use `Classical.choice`. Nothing is computable, plans apart.
- *Lines*: theory 1,061; new results and examples 145; starts under change 52; comparison 1,045, of which about 230 are adapters. The originals of the 50 take 567 lines, and 1,689 with the 137 Cascade theorems they use, definitions excluded. So the theory replaces those 1,689 lines, but theory and comparison together are longer.
- The two items on lost links and the one on weighted records are clients. Their lemmas are long and owe little to the theory.

## Capabilities

- **Met**: 1, 3, 5, 6, 7, 8 (`choosing_helps`), 10 (`one_or_two_reports`), 18(a), 18(b).
- **Partly**:
  - 4: smallest groups are pairs for single answers; existence for finite states was not proved.
  - 11: plans run, and there is a lower bound on readings.
  - 13: persistence only.
  - 14: withdrawal enlarges, and support can be alternative; grounds resting on grounds are absent.
  - 16: present and original values, not unperformed readings.
  - 18(c): only with the original definitions of links.
- **At risk**: 2 and 12. "Does not apply" has no place among demands, and no procedure computes a verdict.
- **Not tested**: 9, 15, 17, 18(d).

## Smallest obstacle

For questions about the *present* that no test revives, bounded groups decide the whole (`gather_labels`). For the *start* they do not. `B2Origin` gives an exact recursion, one reading at a time (`fromStart_succ`), but no condition on the tests alone. Missing:

> Characterize, without mentioning plans, the systems `M` such that for every `k`, every finite set `Γ` of starts and every upward closed `D` in which each member contains a member of size at most `k`: if for each `K ⊆ Γ` with `|K| ≤ k` some plan breaks every group of `D` within `K`, then some plan breaks every group of `D` within `Γ`.

The proposals show that losing nothing suffices for single-valued questions and is not necessary for joint settlement. I proved neither here.
