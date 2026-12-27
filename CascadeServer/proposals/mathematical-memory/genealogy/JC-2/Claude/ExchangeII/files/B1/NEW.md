# Three consequences

## 1. Seeing refusals replaces choice

A finite set of n + 1 cases is examined by tests that change nothing. Each test, on each case, either gives one reading or cannot be done at all. A question is given whose answered groups of cases are closed under passing to smaller groups. Suppose some adaptive strategy, which never attempts a test that cannot be done on a case still possible, always reaches an answered group. Then there are at most n tests, fixed in advance, such that attempting all of them, and noting which could not be done, also always reaches an answered group. If a test may only be tried when it is sure to be possible, this fails: with a box that has two possible contents and two modes, and a reading of the contents for each mode, a strategy succeeds and no fixed list does.

## 2. A strategy must do something that sees the difference

A system is examined by actions that each give one reading and may change the system. Some transformation of the system alters neither the reading nor the working of any action outside a set B. If a strategy tells apart a system and its transform, then on that system it performs some action in B.

## 3. Withstanding lost tests

Finitely many tests that change nothing are all done, and up to k of them, unknown in advance, are then lost. What remains always determines the answer to a question with one true answer per case, if and only if any two cases with different answers are told apart by more than k of the tests.

---

# Names, status and search

| | Lean (`Further.lean`) | status |
|---|---|---|
| 1 | `Acts.list_of_win`, from `Acts.exists_enough_card`; failure: `Acts.refusal_needs_choice` | proved, no sorry |
| 2 | `Acts.must_do`, from `Acts.Plan.unseen` | proved, no sorry |
| 3 | `Acts.withstands_iff` | proved, no sorry |

All use only `propext`, `Classical.choice`, `Quot.sound`.

I searched the corpus copy by text, not exhaustively, after proving them.

1. Not found. The nearest is `Choice.Transversal.exists_sufficient_card_le_of_settleable`, which bounds the tests by depth and number of outcomes, for tests that can always be done. The failing example is a small variant of `blocking_needs_choice` in the second examination, so it is not new. The bound of n tests for n + 1 cases is, I believe, a standard refinement count outside this corpus.
2. Its use for one kind of organization is in the corpus (`LosingLinks.run_cut`, `imposes_of_original`). I found no general statement.
3. Not found for tests and questions. `Support.Additivity.established_iff_survives` and `Withdrawal.SurvivalDepth` treat up to k faulty or deleted sources of claims. The statement is the usual distance condition of error-correcting codes.
