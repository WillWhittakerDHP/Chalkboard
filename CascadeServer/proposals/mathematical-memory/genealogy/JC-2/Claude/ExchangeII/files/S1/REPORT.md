# Overlapping answers: one short list always suffices

**Answer.** Yes, polynomial. In a system with n states there is one fixed list of at most (n³ − n)/2 operations that settles for good *every* question, overlapping or not, that any strategy settles for good. The list depends on the system, not on the question.

## Definitions (Main.lean)
- `ForGood eff I`: sets Γ of present states such that, for every further list u, the image of Γ under u lies in I. For a question, I is `answers (reply R)`: sets with one common acceptable answer.
- `ListSettles read eff F J w`: every set of present states left by w, one for each run of readings, lies in J. `listSettles_iff` proves this says: for each start x and further operations u, some y is acceptable in every present state still possible.
- A strategy is the supplied `Win (exact read eff) (ForGood eff I) F`. F is a finite set of n states that the operations do not leave.

Readings of the further operations are not used. Allowing them would change nothing for the constructed list: states it leaves together are never told apart later (argued).

## Established
Proved, with only propext, Classical.choice and Quot.sound:
1. `one_list_for_every_question`: the statement above, for all families closed under subsets.
2. `win_iff_short_list`: a strategy exists iff a list of length ≤ (n³ − n)/2 does, for any relation R.
3. `Layers.pairs_do_not_decide`: six states where a list does for each pair all that can ever be done, every pair it leaves together shares answers for good, and the question is unsettled; one more operation settles it.
4. `Counter.exponential`: if the start is known to lie in a part the operations can leave, the shortest list can be exactly 2^k with 2k + 2 states, with single answers and no readings.

Proof of 1.
- w₁ (≤ n(n−1) operations) takes every state to one that can be returned to whatever is done.
- w₂ (≤ (n−1)·C(n,2)) tells apart or merges each pair until each remaining pair can never be told apart or merged. Each step lowers (number of distinct reading-and-state pairs) − (number of distinct readings), which starts at most n − 1.
- Let S be all that w₂ can leave with the readings it gives from p, a state left by w₁. No list separates or merges states of S, so on S a strategy is just a list v, and v(S) is settled for good.
- p can be returned to: some t takes p·w₂·v back to p. Then v·t·w₂ maps S into S without merging, hence onto S. So S is an image of v(S), and was already settled for good.

What governs the difference: not overlap, but whether the family of possible starts is one the operations do not leave. If it is, unmergeable sets can be brought back, so long searches among sets of states are never needed. If it is not, a set can be forced along an exponential path. With overlap, pairs still govern the *work* (merging and separating); the additional step is moving first to returnable states.

Computed (`search.py`, `exh3.py`):
- Random systems with 3 to 6 states, about 3.4 million system–question instances. A strategy existed exactly when a list did.
- The longest shortest list found was 4, 9, 16, 25, that is (n−1)², for single and for overlapping answers alike.
- For n = 3, all systems of at most two operations, against all eight overlap patterns in which every state has an answer: maximum 4.

Known, not proved here: Černý's automata with "which state?" need (n−1)² operations, so a quadratic lower bound holds already for single answers.

## Supplied mathematics used
- From Acts: `Cov`/`Win`, `steps`, `exact`, `exact_open`, `post`, `Down`, `answers`, `answers_down`, `reply`, `mem_answers_reply`, `told`.
- From Lists: `after`, `readings`, `lists`, `after_nil`, `after_cons`, `after_append`, `readings_append`, `readings_append_inj`, `length_readings`, `after_mem`, `exists_short`.
- Nothing from Tools or Further. `Deals`, `Deals.short` and `exists_list` were read but not used.

## Help and hindrance
- Helped: `exists_short`, stated for an arbitrary action on positions, applied unchanged to two-element sets and to single states. `Cov` as an inductive predicate made "a strategy on inseparable states is a list" a short induction, with no plan trees. Treating a question as any family closed under subsets made it natural to ask for one list for all questions.
- Hindered: `Deals` is tied to one single-valued f, and its conclusion "alike for f" hides the useful condition, never separable *and* never mergeable. The supplied quartic count bounds pairs independently; the counting above replaces it. `Lasting` looks one act ahead, so I defined `ForGood` for all lists.
- The return argument is not in the supplied files; it is the standard idea of minimal images in finite transformation semigroups.

## Smallest unresolved statement
Let L(n) be the least length that always suffices for a settleable question on n states. Then (n−1)² ≤ L(n) ≤ (n³ − n)/2. Is L(n) = (n−1)²? For "which state?" without readings this is Černý's conjecture. A smaller step: can overlapping answers ever need a longer list than single answers on the same number of states?

## Exposure
A wildcard line count and a folder listing showed the names and sizes of Compare1/Compare2 and the names Audit.lean and kernel.log; none was opened. The search of PresentQuestions showed proof fragments as well as statements. The session itself displayed a memory index and four task titles; not used.
