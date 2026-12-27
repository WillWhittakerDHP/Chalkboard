# Edition B3: premises first, present objects kept

## Order of construction

1. **Warrant** (`Premises` §1). Premises admit `fam base prem S`; a response is warranted when acceptable throughout. A test supplies at `x` the premise "it reads what it reads here" (`facts`). `everywhere_iff` turns warrant at every situation into a condition on pairs, for one-answer questions. This gives sufficiency, `Resolves` and coordinates as tests. `report_iff` does the same for tests with several outcomes or none.
2. **Blocks** (§2), the smallest unresolved groups. Premises resolve iff they exclude part of every block (`resolved_iff_excludes`), for any downward-closed question with enough blocks. This permits overlapping answers, catalogues and coverings.
3. **Gathering** (§3). `Can` is reachability over positions (access, family still admitted). Trees are proved equivalent to it once (`exists_tree_iff`). This permits traps, residues, changing access and question trees.
4. **Disturbance** (§4). The record of a list is one premise about the original situation. "Lasting" is one joint demand on the present (`lasting_iff_joint`, answers may overlap).
5. **Records with losses** (`seen_iff`). What remains of a strategy's record is which tests were performed plus the readings kept. It is again one test in the sense of step 1. For one-answer questions this answers C1's question about what an adaptive record contains; `choice_is_evidence` is recovered.

## Result

49 of 50 theorems are recovered with identical statements (`Match.lean` compares the terms), resting on no Cascade theorem. One is partial: `sufficient_records_iff` needs the inclusion–exclusion theorem `recordsDetermine_iff`. The ten definitions are kept. No hypothesis was added. `Nonempty A` proved unnecessary in `sufficient_partIssue_iff`, `sufficient_iff_confusedPairs` and both greedy theorems.

"Rests on nothing" measures independence, not novelty. Some supporting facts were proved again by the original argument, or nearly copied: `cut_shadow`, `unlinked`, `links_left`, elementary laws of runs, the two upper-set constructions, the witnesses of the examples.

## Better and worse

**Better.**
- Static readings: one pair lemma replaces several separate arguments; the selections behind `allResolve_iff_resolves_of_exact` disappear.
- What lasts: a potential (records gained, futures lost) replaces treating each pair separately, giving (n−1)·C(n,2) for n⁴; the pair criterion no longer needs the equivalence of strategies and lists.
- The greedy bound follows from `log x ≤ x − 1`, without harmonic sums.
- `not_preserved` is one move on two situations.
- `imposes_of_lasting` shows its general step: a change that no performed test sees (`course_of_shadow`).

**Worse.**
- `settleableOn_of_recurs`: 35 lines against 20 plus a lemma. Schedules are not premises.
- `allBut_kWitnessed_iff`, `perResponse_eq_obstruction`: longer, because good existing lemmas were bypassed.
- `exists_lasting_partIssue_length_le` itself needs extra lines to weaken the better bound.

**Unchanged in substance:** `lasting_of_all`, `not_settleable_indicators`, `maximal_insufficient_eq_agree`, the examples.

## Adapters, choice, size

`Adapters.lean` connects `Sufficient`, `AllResolve`, `Resolves`, `Excludes`, `orAmong`, question trees, `SettlesPresent`, `Greedy` and the organization model. Classical choice is used throughout. Real uses: an answer for each later course (`lasting_iff_joint`), assembling trees from branches (`exists_tree_iff`), a common bound on allowances (`go_bound`).

Lines: theory 578, adapters 370, comparison 631 (proofs with statements 529), new results 131. The 50 originals take about 567 lines. The 49 recovered ones use 117 other theorems, about 980 lines; about 340 of those (31 theorems) serve only the sample, so at most that much could be retired. These counts come from a script reading the dependency graph and are approximate. The edition is therefore not a saving at this size.

## Lost or changed

No sample statement is lost. The account does not explain `inqImp`, schedules, inclusion–exclusion, or facts about organizations; it only hosts them.

## Capabilities

- **Checked here:** 4 (finite families, pairs), 5 and 6 (`triangle`), 7 (`no_block`), 13 (persistence only).
- **Partly:** 1 and 3 (the reductions, not every requested example); 14 (loss of readings, not dependence or re-admission); 16 (present, lasting and original questions, but not what an unperformed test would have read); 18(a), 18(b), 18(c), re-proved, but with the old definitions imported, so the "old route absent" test is not met.
- **At risk:** 8 and 9. `seen` accounts for choice once a strategy is given; premises do not say when one exists. 11: allowances are bounds, but no strategy was run.
- **Not tested:** 2, 10, 12, 15, 17, 18(d).

## Smallest block

The pair argument stops at overlapping answers: three states may be unresolved though every two are resolved. I could neither prove nor refute:

> There is a polynomial p such that, for every model `D`, every finite `F` with `D.effect e x ∈ F` for all `e` and `x ∈ F`, and every `R : X → A → Prop`: if `∃ w, D.SettlesPresent F (lasting D.effect (mentionSome R)) (preset w)`, then such a `w` exists with `w.length ≤ p(F.card)`.

For one-answer `R` it holds with p(n) = (n−1)·C(n,2). A proof would need a measure on groups that replaces pairs; a refutation would show that the account needs positions, not pairs, for lasting questions.
