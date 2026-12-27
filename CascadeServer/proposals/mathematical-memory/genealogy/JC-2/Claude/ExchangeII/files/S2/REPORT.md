# Overlapping answers: is there always a short fixed list?

**Yes.** With `n` states and any acceptability relation, if from each starting state the finished record of some strategy settles the question for good, one fixed list of at most `n³ − n` operations settles it for good. Overlap costs nothing in the order of the bound. `Main.lean` elaborates with no sorry, new axiom or `native_decide`; axioms are at most `propext`, `Classical.choice`, `Quot.sound`.

## Definitions
- `Plan`: stop, or do an operation and continue according to its reading. `Plan.record` and `Plan.final` give the finished record and the last state.
- `ForGood S`: there is `ans : List E → A` such that after any further list `u`, `ans u` is acceptable at `run u x` for every `x ∈ S`. `ans` sees only which operations were done; `u = []` is the present.
- `SettlesPlanAt p x`: `ForGood` holds of the last states of all starts with the same record as `x`.
- `SettlesList w`: the same for a list. Checks: `settlesList_iff_fixed` (a list is a plan that ignores readings) and `forGood_iff` (equivalently, every later image of `S` shares an answer).

## Established
| Statement | Status |
|---|---|
| `exists_list_le_cube`: the answer above; the strategy may differ from start to start | proved |
| `exists_list_cube`: the same for any family of groups closed under subsets and operations, on any finite `F` the operations do not leave | proved |
| `present_only_long`: tracks of pairwise coprime lengths `pᵢ ≥ 2` that turn together, one resting state, one answer per state, `1 + ∑pᵢ` states (`card_tracks`). Knowing the present answer *now*, not for good, takes exactly `∏pᵢ` operations | proved |
| `some_starts_long`: a similar system, `3 + ∑pᵢ` states, one answer each. If only some states can be the start and operations leave that set, settling for good takes at least `∏pᵢ − 1` | proved (state count by hand) |
| With the first `k` primes these products exceed every polynomial in the number of states | argued (standard prime estimates) |
| Some questions need `(n−1)²`: no readings, each state its own answer, Černý's automata | argued from Černý's theorem; not formalised |
| Largest shortest list found: 4, 9, 16, 25 for `n = 3, 4, 5, 6`, with or without overlap | computed |

The computation is exhaustive only for `n = 3`, two operations and two-valued readings (`ex3.py`). The rest is hill-climbing with 2–3 operations (`s.cpp`), so those figures are lower bounds on the maximum.

## Why it works
1. Bring every state to a *recurrent* one, reachable again whatever is done: at most `n(n−1)` operations.
2. Among these, while two states with one record can still be told apart or made to meet, do so. Each such step takes at most `n²` operations and either adds a record or removes a possibility, so there are at most `n−1` steps.
3. Now a group with one record moves rigidly. Take it wherever a strategy would settle it. One member can be brought back to its own start; repeating the list then carries the group injectively into itself, hence onto itself. So the group is an image of a settled group. "For good" survives operations, so it was settled already.

Pairs still do the work. They decide when the group can no longer be *reduced*, not whether the question is settled; the second follows from recurrence.

**What governs length.** Not overlap. Two conditions do: being settled must survive further operations, and the operations must not leave the set of possible starts. Drop either, even with one answer per state, and lists can be longer than any polynomial.

## Use of the supplied mathematics
Used in proofs, all from `B5Shared` and `B5Acting`: `Shared`, `run`, `readings`, `run_append`, `readings_append`, `length_readings`, `readings_append_eq_iff`, `run_mem`, `exists_read_ne`, `exists_run_short`.

Not called but copied in outline: the count of records against (record, value) pairs in `exists_parted_of_stable`. My `exists_rigid` is that argument with the state itself as value, and with the hypothesis that every pair can be parted removed.

Not used: `B5Rounds`, `B5Cube`, `B5New`. From `PresentQuestions` I took no theorem, but its statements on preserved, downward-closed issues suggested the general form `exists_list_cube`.

**What helped.** The two-sided count, and `exists_run_short` being stated for an arbitrary goal.

**What stood in the way.** `exists_parted_of_stable` assumes every pair can be parted and concludes that every pair is. Here some pairs never part, and "never part" is not transitive, so no value `g` turns this into an instance of it. `Shared` and its smallest failures invite a search for larger obstructing groups in place of pairs; that was not needed.

## Limits
The bound counts all `n` states, or an `F` the operations do not leave. No attempt was made to improve the constant; counting unordered pairs should roughly halve it.

## Smallest unresolved statement
Is `(n−1)²` enough? With no readings and one distinct answer per state this is Černý's conjecture, so a proof is not to be expected here. The part specific to this problem: **can a question with overlapping answers, on `n` states, need a longer list than every question with one answer per state on `n` states?** None was found for `n ≤ 6`.
