# Attribution: verdict, support, credit

Lean: `/tmp/claude-0/s/285422884652/scratchpad/lines/N4/Main.lean` (compiles; no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only).

## 1. What the corpus has

Names and statements are the corpus's. The last three columns are my reading.

| Result | Bearer | Determination | Link |
|---|---|---|---|
| `InterventionEquivalence.no_profile_attribution` | barrier | the cart stops | first closed barrier on the route |
| `Occupancy.Attribution.correction_changes_iff` | occupant | reported condition | `occBearer`: occupant at the report's date |
| `Reference.Designation.absent_designation_invisible`, `designation_separates` | candidate | absence | `desig`, which the native world loses |
| `Reference.Designation.no_withdraw_on_admitted`, `no_withdraw_on_contents`, `withdraw_via_support` | source | a content claimed | `support` |
| `SourcedOrganization.no_withdraw_on_expansion` | supplier | a meaning supplied | which supplier gave it |
| `EntryLedger.fut_withdraw_question_iff` | document | a clause in force | `acceptIndex` |
| `Signature.sig_any_eq_iff` | named report | "some report is true" | which reports are true |
| `Histories.Records.image_update_eq_iff` | report | a ground in force | report ↦ ground |
| `Reopening.Examples.SameFamily.withdrawal_differs` | premise | an excluded situation | which premises exclude it |

**Compiled dependencies.** `no_profile_attribution` has no user. In the graph the barrier, designation, expansion, signature and ledger theorems share no declaration with one another. None of them uses `Withdrawal.SurvivalDepth.sameAtDepth_iff`, although two of them follow from it.

## 2. The law

"A function cannot separate equal inputs" explains each non-existence proof and is not worth naming. What is shared is a finite **support** `A`, the sources a determination now rests on, and three accounts of it:

* **verdict**: `A` is nonempty;
* **support**: `A` itself;
* **credit**: the members of `A` that come first in a precedence.

**From verdict to support.** Withdrawing `T` removes the determination iff `A ⊆ T`. The corpus already has the bounded law (`sameAtDepth_iff`): withdrawals of at most `k` sources tell two supports apart unless they are equal or both have more than `k` members. I add the question of grain:

* `grain_answers_iff`: a record keeping sources only up to `f` answers withdrawal `T`, for all finite supports, iff `T` divides no class of `f`.
* `least_grain`: for a repertoire of withdrawals, the least sufficient record identifies two sources exactly when they lie in the same withdrawals.
* `verdict_grain`: the bare verdict answers only the withdrawal of nothing or everything.

**From support to credit.** `credit_iff_pairs`: on a class of supports closed under taking pairs, two precedences give the same credits iff they agree on every pair that can be present together. That order is what must be added to the support.

**Derived from these**, with the corpus's statements:

* `Instances.sig_any` (depth 1) and `Instances.ledger_question` (every depth), both from the bounded law;
* `Instances.no_withdraw_contents` and `Instances.no_withdraw_expansion`, from the criterion in section 3;
* `Barriers.no_profile_attribution'`, from the credit criterion.

**Does it have content?** Some. The proofs are short, and the two non-existence instances gain little beyond being placed. The gain is in the "iff"s: they say how much attribution a use needs. The barriers are *not* an instance of the withdrawal law. Releasing barriers recovers which are closed and never their order. So the corpus has two different failures under one phrase, "same verdict, different grounds":

1. The link is invisible now but shows under some withdrawal (sources, documents, suppliers).
2. The link shows under no intervention on the verdict (barriers). Only a reading of another kind restores it: `Barriers.one_reading_restores` uses one arrester reading with both barriers closed.

## 3. When the coarse account suffices

* `verdict_suffices_one`: on a class of supports, the verdict decides the outcome of withdrawing `T` iff `T` removes all the nonempty supports or none.
* `verdict_suffices_depth`: it decides every withdrawal of at most `k` sources iff every nonempty support has more than `k` members, or only one nonempty support is possible.
* `credit_forced_iff`: all linear precedences credit alike at `A` iff `A` has at most one member.
* `but_for_iff`: withdrawing the credited source removes the determination iff it stood alone.

**Barriers.** `profile_names_arrester_iff`: on a set of admitted settings, the stop profile with the setting names the arrester iff no admitted setting closes both barriers. This contains both `no_profile_attribution` and the positive case `arrester_agree_unless_both`.

**Sources.** Supports `{0}` and `{1}` with source 0 withdrawn: one is removed and one is not, so neither the contents nor the family suffices.

**Dated occupancy.** `occupancy_correction_iff`: when a replacement date moves later, the old bearer determines the corrected bearer iff no report falls between the two dates or none falls after both.

**The two sufficiencies pull apart.** Redundancy makes the verdict safe under withdrawal and makes credit ambiguous. `no_coarse_account_for_both`: if a class has two different nonempty supports and the verdict answers every single withdrawal, then at every nonempty support credit depends on the precedence. `Barriers.release_contrast` shows both sides on the barriers.

**Composite links.** Reports go to handles, and handles to bearers. `Composite.correction_iff`: after one handle is corrected, the old bearer determines the new one iff nothing changed or no other handle had that bearer. This is the condition of `image_update_eq_iff`, so the set of grounds can be corrected as a set exactly when each ground determines its correction (`grounds_correctable_iff`, whose proof uses that theorem).

## 4. How much depends on attribution

Counts are over declared uses among the modules present, so they are only indicative. A development with its own source type is missed, and native reports are counted even where their source is idle.

* 875 of 21,303 theorems reach `Cascade.Answer.Field`. Of these, 782 reach none of: named-premise supports, the source ledgers I listed, native `Report`, or `occBearer`.
* About 2,150 theorems reach at least one of those four.

So most mathematics of questions and answers is stated without attribution. Withdrawal is where it enters.

* **Does not notice.** `Erasure.admitted_anon`: ascribing every claim to source 0 leaves the admitted family unchanged. Hence `flat_field`, `belnap_correspondence` and `separated_field`, which concern present answers, could be stated for unsourced claims.
* **Breaks.** `Erasure.withdraw_anon`: after the same erasure, withdrawing source 0 leaves a different family. `withdraw_via_support` has no unsourced form.

**Unexplained types.** `Field (Γ : Set M) (q : M → A)` takes situations `M`, answers `A` and the question `q` as given. `Support.fam` adds premises `P` as bare names, and `Readings.Space` takes `base`, `cons` and `ans` as fields. Nothing at this level says who poses `q`, why `A` is the range of acceptable answers, or what makes an element of `M` a situation of the subject. The formula languages explain part of this: `Language.Question` is a presupposition and a body, and a native `World` has reference, existence and values. There a question's answers are fixed as yes, no or inapplicable, again without a source.

A support is therefore a set of *names*. That two names are two sources, and that a source is independent of another, is assumed throughout.

## 5. Limits and rival

* Each source here suffices alone. Grounds needing several premises jointly have several minimal removing sets; `surv_sdiff_congr_iff` covers that case for verdicts. I have no credit law for it.
* Precedence is given. Nothing here derives it, or says that being first is what causing consists in.
* **Rival:** attribution is only future equivalence, so the least record for all withdrawals is all there is to it. The barriers separate the views: under every release the two accounts are equivalent, yet their arresters differ. Someone who denies that the arrester is a further fact loses nothing the stop readings could show. The corpus takes the arrester as a reading, and that choice is not proved.

**Next problem.** Let grounds be sets of premises. Define credit for a ground completed first, and find the least record that answers both withdrawals of at most `k` premises and credit.

**Known mathematics** (from memory, not checked): why-provenance in databases, assumption-based truth maintenance, Myhill–Nerode equivalence, and preemption in the literature on causation.
