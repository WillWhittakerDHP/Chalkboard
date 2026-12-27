# Account

I read the original statements and proofs before writing, and several short proofs stay close to them (`hull_does_not_update`, `shared_polarity`, `maximal_insufficient_eq_agree`, the losing-links pair).

## Order of construction

1. `B5Shared`: `Shared R S`, some response is acceptable throughout `S`. One lemma (`shared_eq_iff_of`) turns "a common answer" into "any two agree". It gives cells of functions and relations, joint tests, smallest failures (Mathlib's `Minimal`) and greedy covers.
2. `B5Rounds`: `Win`, being sure to reach a goal within `n` rounds, over any positions, and `Wins`, without a bound. A comparison lemma gives every monotonicity statement. Undisturbed tests, timetables and changing access are choices of position; so are tests that alter the state (`exists_settlesPresent_iff_wins`).
3. `B5Acting`: lists of tests that read and change a state, and one list for all pairs.
4. `B5Cube`: marginals of weights on a cube.
5. `B5New`: a corollary and small examples.
6. `B5Compare`: adapters, then the 50 theorems. Each statement is taken from the original by `type_of%`, and `Check.lean` confirms that the types are identical.

## Result

All 50 theorems are recovered: `reach` reports no sample theorem and no other Cascade theorem for each. Axioms are at most `propext`, `Classical.choice` and `Quot.sound`. Of the 10 definitions, 5 have a counterpart proved equivalent, `lasting` has one only for single-valued questions, and 4 are original kept.

No hypotheses were added. Classical choice is used as in the corpus, for example to assemble a strategy from one per outcome.

## What it explains better

- About 20 statements on answers, cells, pairs and joint tests are one lemma.
- The bound `n⁴` for one list settling every pair becomes `(n - 1) n²`. Exact merging of states, which the corpus proves separately with `n³`, is then a case.
- `not_preserved` follows from two states, not from a theorem on adaptivity.
- The logarithmic bound for greedy lists needs only `log x ≤ x - 1`.
- The marginals theorem holds for rational-valued functions and infinite families.

The corpus already has general lemmas on traps and simulation of strategies (`StrategyTraps`), so `B5Rounds` partly repeats them. What it adds is the bounded form and the passage between the two.

## Lines

- Theory: 723, and 61 in `B5New`.
- Comparison: 829, of which about 200 are adapters.
- Original proofs of the 50: 567.
- The originals rest on 137 further theorems, 1122 lines. By the dependency graph only 31 of these, 340 lines, have no user outside the sample. The other 106 must stay, so **as an addition this edition makes the library larger**. It replaces 907 lines by about 1,550.

A test on edited copies of two real modules (`edited/`): `PresentQuestions` goes from 599 lines to 563 and `ForgettingWords` from 100 to 52, with the better bound in both. The three direct importers of `PresentQuestions` that I left unedited compile against the copies; five transitive importers were not rebuilt. The copies import `B5Acting` (214 lines), so this change also adds lines: 84 saved, 214 added. Its gain is the bound, not size.

Fourteen sample items would be better subsumed than kept as named results. I would introduce 20 of the 60 items today, 23 not, and am uncertain about 17.

## Lost or changed

No statement is lost. My theory has strategies only as a proposition ("one can win"). A strategy that can be run, with its tests and answers, still needs the original tree type; the adapters pass between the two. `lasting` for questions with overlapping answers has no counterpart.

## Capabilities

*Met, by a checked statement:*
- 1, common response against constant answer, including the empty state
- 4, smallest failures on finite sets, and pairs
- 5, 6 and 7, the three separating examples
- 18(a) and 18(b), through `forall_shared_joint_iff` and `Settled.shared_of_agree`, with only Mathlib present. For 18(a) this is separation of pairs with different answers, so single-valued questions only.

*Partly met:*
- 3: relational cells and silence are treated; I built no separate example of an unsettled silent situation.
- 11: bounds on the number of tests, but no strategies as objects.
- 13: persistence under restriction, not equality of reports under all later exclusions.
- 16: present and lasting values only.
- 18(c): both organization theorems, with original definitions.

*At risk:* 11 and 12. Nothing here runs or computes a verdict, and `Win` is a proposition.

*Not tested:* 2, 8, 9, 10, 14, 15, 17, 18(d). I expect 8 to be expressible with `Wins`, but have not built the example.

## What blocks further progress

The proof allows `n²` presses for each pair it settles. The exact statement I do not have, with `F`, `read`, `eff` and `f` as in `exists_list_cubic`:

```lean
∃ w : List E, 6 * w.length ≤ F.ncard ^ 3 - F.ncard ∧ ∀ x ∈ F, ∀ y ∈ F,
  readings read eff w x = readings read eff w y →
    ∀ u, f (run eff u (run eff w x)) = f (run eff u (run eff w y))
```

For merging states without readings this bound is, as I recall, a classical theorem resting on a result about set pairs that I did not look for in Mathlib. I do not know whether it holds with readings.

The obstacle to a smaller library is different and is not mathematical: 106 supporting theorems have other users, so the savings need those users to be moved too.

No accidental exposure to other editions or proposals.
