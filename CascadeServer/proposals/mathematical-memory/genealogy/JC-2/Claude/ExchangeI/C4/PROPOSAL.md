# One relation: acts that may be blocked

**Files.** `Main.lean` and `Evidence.lean` import Mathlib only; `Bridge.lean` connects them to the corpus. All elaborate without `sorry`, new axioms or `native_decide`.

## What Inquiry is

One primitive, `T e x o x'`: act `e`, done in situation `x`, may read `o` and leave `x'`. If nothing is related, the act is **blocked** at `x`. One judgement, `Win T I S`: from the possibilities `S`, finitely many acts on each branch, none ever blocked, lead into the family of states `I`. A plan (`Plan`) is a witness (`Plan.win_iff`).

I expected to need further primitives. Each candidate turned out to be a choice of situation or act:

| Notion | Where it went | Theorem |
|---|---|---|
| acceptable answers | replying `y` is an act, blocked where `y` is unacceptable | `question_is_act` (some reply exists) |
| allowance | the situation carries a purse | `budget_is_situation` (`∅ ∈ I`) |
| access that readings remove | the situation carries the access | `Bridge.settleableFrom_iff` |
| original value | the situation carries it untouched | `Bridge.adaptive_iff` |
| fixed lists | readings go into a sealed envelope | `fixed_is_sealed` (`∅ ∈ I`) |
| several possible readings | the situation carries how later acts will turn out | `several_readings_is_situation` |
| grounds resting on others, joint support | the situation carries which grounds are good | `dependence_is_situation` (any antitone dependence) |

So acts with at most one outcome would do; I keep the relation for use. It pays for blocking, reading and effect:

- *Blocking.* `mute_blocked`: every outcome leaves one answer, yet the question is not settled.
- *Effect.* `effect_is_needed`: no exact undisturbing tests on any finite state reproduce both verdicts of a lock that a strategy opens and no list does. Noisy undisturbing tests are not covered.
- *Transcripts* (defined from acts). `state_is_not_enough`: no operation on states withdraws a report.

**Before Inquiry:** relations and images, minimal members of an up-set, closure operators. **Independent of it:** probability, prices, organizations, the logic generating contents.

## Laws and boundaries

- *Sequence:* `Win T` is monotone, extensive and idempotent (`Win.mono`, `now`, `Win.seq`).
- *Conjunction:* holds for acts that leave the situation alone (`Win.inter`), or if the first result is preserved (`Win.keep`). It fails when either of two bits can be read but only one (`conjunction_fails`).
- *Alternatives:* `Win I ∪ Win J ⊆ Win (I ∪ J)`, strictly (`alternatives_strict`).
- *Restriction:* `Win.restrict`, for issues closed under subsets.
- *Iteration:* well-founded only.
- *Failure:* `Win.not_iff`: `S` is unsettled iff it lies in a family of states, none in `I`, that every performable act can stay in.
- *Learning or change:* an act never adds a possibility iff it is a restriction (`learning_iff`).
- *Withdrawal:* withdrawing a **reading** always enlarges what is possible (`withdraw_reading`). Striking out the whole **entry** does so for undisturbing acts (`withdraw_entry`) and not in general (`striking_an_act`).

## Existing declarations

Checked in `Bridge.lean`:

- `mentionSome`, `partIssue` are `issue`, by `rfl`. `Issues.MentionSome.IsObstruction` and `Withdrawal.Grounds` become one `least`; the corpus already links them (`isObstruction_iff_isGround`).
- `Observation.Resolves`: `resolves_iff`, needing an answer to exist.
- `Settling.Remedies.SettleableFrom`: `settleableFrom_iff`, needing a response to exist. `Settleable` and `SettleableD` are instances by the corpus's own lemmas. They could be **replaced** by `WinIn`.
- `AdaptivePlans.Model.adaptive`, `.fixed`: `adaptive_iff`, `fixed_iff`, for pairs arising from a question. `no_adaptive_iff` follows from `Win.not_iff` in that case. **Lost:** arbitrary pair relations `D`.
- `FutureTests.Calculus.post` is `im`, by `rfl`.
- `Revision.Inquiry.withdraw`: `withdraw_is_plain`. **Lost:** the entry structure is hidden in the background law, so correction and re-grounding still want it as a client.
- `LosingLinks.imposes_of_original` is re-proved with its own hypotheses from `Losing.run_cut`, which knows nothing of organizations.

Proposed, not checked: `BoundedDisturbance.Tree` merges with `Plan`; `UnknownEvents.possible_iff_exists_course` looks like a case of `several_readings_is_situation`; `Records.reading_exact_iff` generalizes `past_iff` and should stay.

**Clients, not parts:** revision policies, dates, ledgers, retention, losing links, noisy and priced tests.

## Where the costs went

- Situations grow. The oracle makes a finite family infinite, so `fixed_iff_splits`, `win_reading_iff` and `verdict` cannot be used after that translation.
- Users must supply the background law `σ` for dependent grounds; the theorem does not find it.
- Side conditions: some reply exists, or `∅ ∈ I`.
- `verdict` ranges over all subsets; its guaranteed fuel is `2^|X|`.

## Capabilities

**Met, by theorem or example:** 1 (`single`, `empty_mem_issue_iff`), 2 (`four`), 3 (`exact_test`, `mute_blocked`), 4 (`mem_iff_least`, `least_single`), 5–7 (`overlapping`, `triangle`, `no_least`), 8 (`choosing_beats_lists`), 9 (`each_not_all`), 10 (`same_now_apart_later`), 11 (`both_good`, `one_not_enough`), 12 (`verdict_settles`, `verdict_never`, `verdict_returns`), 13 (`Win.restrict`, `future_iff_least`), 14, 15 (`change_not_learning`, `past_iff`), 16 (`three_dates`, `Win.not_iff`, `win_reading_iff`), 17, 18(a) `fixed_iff_splits`, (b) `Win.not_of_inseparable`, (c) `Losing.imposes`, (d) `table_updates`, `table_least`.

**Thin:** 14, where the correction of a ground is not treated. 18(d), where only the table of later presents is shown sufficient and least, not the finite-ground record of `Retention`. In 12 the evaluated example uses `#eval`, not a kernel proof.

**Not indispensable to the core:** 17 (dates are responses); the last clause of 15 and 18(d) (facts about images of sets); 18(c) (an instance, valuable as a test). 2 is a reading of states, not a further notion.

## What it generates, and what resists

It generated `noise_needs_choice`. On a finite closed family, with an issue about the present that every act preserves, a strategy settles it and no fixed list does, because a wrong key resets the door unpredictably. For exact acts, `settlesPresent_tfae` says lists suffice there. So single outcomes are a real hypothesis of that theorem.

*Should resist:* average error, prices, comparison of experiments.

*Should fail when weakened:* drop blocking and `mute_blocked` disappears; drop effects and strategies lose their advantage on finite states; drop finiteness and `mem_iff_least` fails (`no_least`).

**Cannot supply:** being right from some time on without knowing when. `right_in_the_end` gives such a guess for a question that `each_not_all` proves no strategy settles.

## Prediction, not examined

If only readings are uncertain and each effect is a function of the situation, lists again suffice: on a finite closed family with finitely many acts and readings, for a preserved issue closed under subsets, `Win T I S ↔ ∃ w, Fixed T I w S`. One finite model where `verdict` says `settles` and the sealed system is unwinnable refutes it.

## Next problem

Find which translations preserve finiteness. The oracle does not; the purse does for a fixed allowance. A criterion would say when the finite theorems and the computed verdict survive a change of situation, and might decide the prediction.
