# Inquiry from standings and acts

`Main.lean` holds the construction, `Recover.lean` the comparison with Cascade; `N1.lean` and `N3.lean` are copies. Everything named is proved; axioms are at most `propext`, `Classical.choice`, `Quot.sound`.

## Verdict

Questions, addressing and presupposition need neither situations nor answers. Situations are exactly what makes every question answerable. Which answer is *right* cannot be obtained; this is proved for a stated class of rules. Nobody is yet shown to *ask*.

## The beginning

A set of **standings** and acts on them. **Assertions** are a chosen family of acts closed under composition and blind to order and repetition.

- "Reached by saying more" is then a partial order (`reach_order`).
- A **deed** is an act on a part of the standing that no assertion touches. N3's indifference to order becomes constancy of the deed on all later standings (`commutes_iff`).
- Two things must be added by hand. *Which* acts are assertions is not fixed by the standings (`assertion_not_intrinsic`). And some combinations must be **absurd**: if everything can be said together, settled deeds never differ (`no_rivals_without_absurdity`).

From here `P` is any partial order of non-absurd standings.

## The steps

| Step | Added | Consequence |
|---|---|---|
| Content, denial, supposition, conditional | nothing: contents are the down-closed sets of standings; supposing visits later standings without moving | `mem_himp`, `mem_compl` |
| Question | a deed | `question_range`: what deeds ask are exactly the down-closed sets containing every complete standing. Two deeds suffice; no meets, finiteness or situations |
| Situation | complete standings below every standing | `situations_iff`: this holds **iff** every question can be settled from every standing |
| Question as content | same | `question_iff_undeniable`: questions are exactly the contents whose denial is absurd, **iff** situations exist. `content_splits`: every content is its double denial together with a question |
| Response, addressing | nothing: a response addresses if it removes a possible deed | `settling_addresses`: whatever settles an open question addresses it, a negative answer included |
| Rivals | unheld standings can be excluded; situations | `rival_of_separative`: N3's rivals without Boolean negation |
| Presupposition | "no deed" as a value | below |
| Acceptable to the asker | a deed that waits only for its complete extensions; for several answers, indifference case by case | `single_valued_iff`, `mentionSome_iff_selection` |
| Report | a truthful map from situations to contents | `report_exact_iff`: what is said and that it was said settle the same questions iff each content implies its own occurrence; `occurrence_exceeds_content` |
| Test | an effect on the subject | `test_is_assertion_iff`: a test is an assertion iff it leaves alone every state giving that reading. `test_keeps_iff`: exactly when it can reopen a settled question |
| Strategy | nothing: a plan whose deeds are tests | `adaptive_iff_plan`, below |

**Without situations.** If every standing can be extended, one question is never settled (`without_situations`). Ideal situations, such as maximal filters, do not help: they settle everything only if they contain a complete standing (`ideal_situation_iff`). If contents combine only finitely, prime ideals serve as situations, but all of them settle a question iff finitely many settling contents exhaust the cases (`finitely_answered`). So Y0's covering condition was hidden in assuming situations.

## Cascade

**Recovered, with content beyond unfolding**

- *Issues*: `isIssue_iff_asks` on given situations; `induced_iff` on derived ones, where only issues whose members lie in an expressible member arise.
- *Single-valued case*: `single_valued_iff`.
- *Adaptive strategies*: `Model.adaptive (disagreements F q)` holds iff one fixed plan, looking only at the present standing, ends with the original answer known. The plan is the same for all `F` and `q` (`adaptive_iff_plan`). A standing must pair the original answer with the present state; the present state alone does not suffice (`present_not_enough`).
- *`Settleable`*: one plan on standings is optimal for every family and allowance at once (`settleable_iff_plan`).

**Only re-encoded:** `Resolves` (`resolves_iff_reports`), unfolded through `planOf`.

**Where a construction contains its target.** In `question_range`, hence in `isIssue_iff_asks` and `induced_iff`, the deed is built from the given set. The derived direction is that deeds ask nothing else. The same holds of `quiet_range`, N3's range without finiteness or guards.

## Failure and lapse (task 4)

For a deed that may be "none", a question has *failed* if nothing said later produces a deed. Its presupposition is *held* if nothing said later makes it fail; that is itself a content, the denial of failure (`secured_iff`).

- By saying more, a held presupposition is never lost and never fails, and a failed question never revives (`no_lapse_by_growth`, `no_revival_by_growth`: near unfolding).
- So N3's failure is reached by saying more, from a standing where the presupposition was not held. N1's lapse needs something taken back.
- **They differ.** In `lapse_is_not_failure`, taking back leads to a standing where the presupposition is neither held nor failed; a later assertion then makes it fail.
- **N1 inside this order.** For "what stands where `q` points?", settled means filled, and failure is impossible (`places_settled_iff`). While `q` points to `p`, only filling `p` settles it; with the pointer withdrawn, `p` may stay empty (`places_lapse`).

So they are two moves on one status, and neither reduces to the other.

## Does every question need an earlier assertion? (task 5)

No. Something is open at a standing iff something more could be said there (`open_iff_extendable`): a question needs a possible *later* assertion, not an earlier one. "Which situation is it?" is the same under every renaming and open at the start (`which_is_uniform`). But "whether `p`" is not, once `p` holds in two situations and fails in a third (`whether_not_uniform`). Something must single `p` out. That is designation, not assertion, and is not supplied here.

## What makes a response acceptable (task 6)

- The question does not determine it: `q` and its opposite are the same question (`question_blind_to_acceptability`).
- Nor do order, situations and plan together. Any rule blind to the names of deeds treats all unconditional plans alike, so none agrees with an outside standard (`no_rule_for_acceptability`). One can read off what the asker would do at a complete standing, but by that rule no asker is ever wrong.

Rules given named deeds or a second party's record are not excluded, but bring in a standard.

**Also taken for granted:** which acts are assertions; which combinations are absurd; that an act is defined at standings not yet reached; complete standings; that reports are truthful; the readings and effects of tests.

## Ledger

| Line | Status |
|---|---|
| Distinction and observation | partly: observation as report; distinct standings assumed |
| Identity, designation and reference | assumed; `whether_not_uniform` shows where it is needed |
| Attribution and predication | not reached: bearers do not appear; N2 and N4 are unused |
| Assertion, denial and commitment | partly: order and denial derived; the family of assertions and absurdity assumed |
| Supposition and conditional assertion | derived, as contents |
| Question formation and presupposition | derived, given deeds |
| Inquiry itself | partly: open, addressed, tested, planned; not *asked*, and no standard of rightness |

## What resisted

A standing has many open questions, and nothing here makes one of them pursued. N3's public act is still missing.

## Next problem

Give two parties plans over one order of standings, each able to take back only what it said. Does disagreement between their deeds at a complete standing yield a standard that is blind to names yet can find one of them wrong, or must one party be privileged?

## Exposure

My directory listing showed file names, not contents, of other `fixed/` and `chk/` folders. A lemma search printed a few lines of installed Mathlib source. Nothing else outside the allowed paths was opened. I read N2's and N4's proposals but not their Lean, and only the first part of N1's.
