# X3 · Examination of L0

**Claims examined.** `red_iff` ("the maps are determined by settling"), and L0's next problem: is there a coarsest observation that suffices now and after every later act?

All Lean results are in `Main.lean`, checked with `leanv` (EXTRA = this folder; `L0base.lean` is an unedited copy of L0). No sorry; at most the standard axioms. Small cases: `small.py`.

## 1. `red_iff` unfolds a definition

"Every state" includes, for each answer a′, the state of all situations where a′ works. Testing on that state is the definition of a reduction. I found no consequence that needs more, so "the maps are forced" should not count as a discovery. Content appears once the available states are limited.

| States tested | Do they force a reduction? | Lean |
|---|---|---|
| A family F, for every R | iff F covers each nonempty cell {O = v, a′ acceptable} by a member whose image is settled | `red_iff_family` |
| At most \|A\| situations, A finite | yes | `red_iff_small` |
| Fewer than \|A\| | no, for every \|A\| ≥ 1 | `red_small_sharp` |
| Finite, A infinite | no: "name a number at least s" | `red_finite_fails` |
| Finite, A compact, acceptable sets closed | yes | `red_iff_compact` |
| Nonempty | yes if an answer exists, otherwise can fail | `red_iff_nonempty`, `red_nonempty_fails` |

The sharp example is L1's hollow question. L1's arity invariants therefore measure what `red_iff` loses on small states.

## 2. The coarsest sufficient observation

Let T be L0's joint question about all futures. Observations are compared by which situations they identify. `suff_lasting_iff` confirms that sufficiency for T means answering now and after every act.

**Exact condition** (`coarsest_iff_star`, proved). A coarsest sufficient observation exists iff every situation has an answer to T and, for each s, all situations sharing an answer with s share *one* answer.

**Meaning** (`coarsest_iff_function`, proved). It exists iff T is equivalent, over the same situations and consulting nothing, to "what is the value of q?" for some function q. So the usual future kernel works exactly for functional questions in disguise.

**Smallest counterexample** (`path_no_coarsest`, `small_has_coarsest`, proved). Three situations, two answers, no action: 0 accepts x, 2 accepts y, 1 accepts both. With two situations, each having an answer, a coarsest always exists.

**Finite test** (`lasting_coarsest_iff_finite`, proved). For finite A and any set of acts, given totality, the only obstructions are an intransitive triple and a critical set of 3 to |A| situations (unsettled, every proper part settled). The bound is attained at every size ≥ 3 (`hollow_no_coarsest`). With infinite A there may be not even a *maximal* sufficient observation (`no_maximal`).

**Action helps, never hurts** (`HasCoarsest.lasting`, `act_creates`, proved). If the present question has a coarsest observation, so does the lasting one. An action can create one where the present question has none.

**Self-updating observations** (its next value depends only on its present value and the act).
- If a coarsest sufficient observation exists and the acts form a monoid, it updates itself (`coarsest_inv`, proved).
- The converse fails (`rotation`, proved). Rotate p situations, p ≥ 3 prime, and ask for one we are not in. A single two-valued observation suffices for ever, no coarsest exists, and the only sufficient self-updating observation separates all p situations. The gap is unbounded.
- *Computed* for n ≤ 30: rotating n situations, a coarsest self-updating observation exists iff n is a prime power. The general statement is *argued*: such observations are reductions mod d > 1, and their join is proper iff all divisors d > 1 share a factor.

**Repair** (*argued*). If a report may be any one of several values, a coarsest sufficient report always exists: report any acceptable answer to T.

## 3. Links

- **L1.** The least number of values of a sufficient observation is L1's rank of T (`values_iff`, proved in L0's language for finite n). If a coarsest exists with n values, every L1 invariant of T equals n (*argued*, from monotonicity and value n on `num n`). A non-integer cost, such as 3/2 for the triangle, therefore rules one out. The converse fails: the path is reduction-equivalent to "which of two?" (`path_equiv_two`, proved), so no invariant monotone under reductions detects its failure.
- **L3.** Not connected.

## What resisted

For self-updating observations I have only a procedure (*argued*), not a law. When acts form a monoid, a self-updating observation suffices for ever iff it suffices now. So for each pair, form the least self-updating observation identifying it, keep those that suffice now, join them, and test the join. Pairwise joins are not enough: with no action and four situations, the hollow question fails only when three identifications are joined.

## Known mathematics

Recalled, not looked up: self-updating observations are close to state reduction of incompletely specified machines (Paull–Unger), where compatibility is also intransitive. I claim no priority.

## Next problem

A device may remember acts as well as its first observation. For rotation it needs 2 observed values but still tracks position. For finite S and A, compare the least number of internal states of (a) a self-updating observation and (b) any device that starts from an observation, updates on acts, and always answers acceptably. Find the smallest question where (b) is strictly smaller, or prove equality under a condition on T.

**Exposure.** Only L0, L1, L3 were read. Saved-note titles appeared in the session context; none was opened or used.
