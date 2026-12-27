# E1

`Main.lean` compiles without sorry, new axioms or native_decide; every main result uses only propext, Classical.choice, Quot.sound. Imports Mathlib only.

## Statement 1: proved, and sharp
- `distinguish_bound`: with n worlds and k = size of the range of the question, a distinguishable pair is distinguished by a word of length ≤ n − k. The action type is arbitrary (empty or infinite allowed). `answers_le`: k ≤ n, so the subtraction is never truncated.
- `distinguish_sharp`: for all 2 ≤ k ≤ n, one action and one pair need exactly n − k. Worlds 0..n−1, action z ↦ min(z+1, n−1), question z ↦ max(0, z−(n−k)), pair 0, 1.
- k = 1: nothing is distinguishable (`one_answer`), so n − 1 is vacuous, not attained. k = n: length 0.

## Statement 2: characterized
Write x ~ y when A(x) ∩ A(y) ≠ ∅. Allowed sets are nonempty (needed).

- **Static** (`exists_coarsest_iff`, any number of worlds): a coarsest sufficient record exists iff **each world x has one answer allowed at every y ~ x**. Transitivity of ~ follows. The coarsest record then identifies exactly the pairs x ~ y (`IsCoarsest.eq_iff`), and it beats records with values in any universe (`IsCoarsest.coarser`).
- **Finite form** (`exists_coarsest_iff_unionClosed`): iff overlapping solvable groups have a solvable union.
- **Finiteness**: not needed for the first form. Needed for the second: A(n) = {m ≥ n} on ℕ satisfies it, all pairs are compatible, and there is no coarsest record (`union_form_fails_infinite`).
- **No smaller test** (`no_smaller_test`): for every n ≥ 3 there are n worlds with every proper group solvable and no coarsest record. So transitivity of ~ is not enough.

- **Dynamic** (`exists_dynCoarsest_iff`, any number of worlds and actions): let x ≈ y mean that s·x ~ s·y for every sequence s. A coarsest record exists iff for each x and s one answer is allowed at s·y for every y ≈ x. This is the static theorem with plans (sequence ↦ answer) as answers (`dynSufficient_iff`). Finite union form: `exists_dynCoarsest_iff_union`.
- **So the form is unchanged but the condition is strictly weaker.** Static existence implies dynamic existence for any actions (`dyn_of_static`). The converse fails: allowed sets {0}, {0,1}, {1}, one action swapping the last two worlds (`dyn_not_static`).
- A coarsest dynamic record is automatically a congruence: its value and the action determine its next value (`IsDynCoarsest.congruence`).

**How far to look (links the two statements).** If a coarsest static record exists and has k values, words of length ≤ n − k decide ≈ (`dynCompat_of_short`). In general n(n−1)/2 − 1 suffices (`dynCompat_of_choose`), and this is attained for every n ≥ 2 with only two answers (`choose_sharp`).

## Small cases
All single-action systems with n ≤ 5: worst length is n − k for each k ≥ 2. Set-valued pairs with arbitrary actions: maximum 0, 2, 5 for n = 2, 3, 4, which suggested n(n−1)/2 − 1.

## In the corpus
- 1: only the weaker bound n − 1 (`fut_of_short_words`, `approx_eq_csr`). I found no dependence on k and no sharpness result.
- 2 static: already there, as selectors and moves: `SufficientPartitions.exists_coarsest_iff_offers_sharing` (any size), `exists_coarsest_iff` (finite, union form), `unionClosed_iff_maximal_disjoint`, and a three-element counterexample. I had the criterion on paper before opening those files, but wrote the Lean after reading them. Not new.
- 2 dynamic, the two horizons, and `no_smaller_test` for all n: not found by text search, which was not exhaustive.

## Interest
- 1 is Moore's bound for finite automata, with the standard partition-refinement proof.
- 2 static is elementary. 2 dynamic is close to state reduction of incompletely specified machines (Paull–Unger). From memory; no literature checked.
- Most interesting: the jump from n − k to n(n−1)/2 − 1 when answers become set-valued. I do not know whether it is recorded.

## Not done
- The horizons are for pairs. For whole groups I have only the crude remark that a sequence matters through the map it induces, so at most n^n cases (argued, not in Lean). The exact group horizon is open here.
- `choose_sharp` uses many actions; the single-action worst case for set-valued answers was not studied.
- No result on finding a smallest record when no coarsest exists.

## Exposure
Read only the corpus view, plus the `leanv` script. The session context showed an index of memory notes and a task list; neither was opened or used.
