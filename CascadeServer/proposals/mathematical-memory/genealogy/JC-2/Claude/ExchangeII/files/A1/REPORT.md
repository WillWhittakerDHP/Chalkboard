# Does the sample descend from acts?

**Verdict.** No, not on this evidence. None of the 50 recoveries needs acts. No recovery uses blocking, reading and changing together in one act. The primitive can store any reduction system at all, so its fit is no evidence. B1's definition of two acts in turn misses a refusal after an unpredictable change. Corrected, it gives a theorem about acts that `B5Acting` cannot express.

"Proved" means in `Main.lean`: no sorry, axioms at most `propext`, `Classical.choice`, `Quot.sound`. "Computed" means read off proof terms by `Deps.lean`, `Deps2.lean`, `Laws.lean`, `Free.lean`.

## 1. Interventions (computed)

**Remove the act.**

| outcome | number |
|---|---|
| unstatable | 0 (every statement is the corpus's own) |
| never used `Act` | 4: `mentionSome_graph`, `hull_does_not_update`, `restrictions_decided_iff`, `exists_forgetting_class_iff` |
| proof breaks | 46 |
| of these, another proof with no more text beneath it | 46 |
| conclusion weakens | 0 |

Text is counted as source lines of all edition declarations a proof reaches. For 44 of the 46, B5's proof has fewer lines. For the two `exists_lasting…` theorems, B5's is longer but gives a better bound; `Rival.lastingLength` and `Rival.lastingByPairs` replace B1's adapter only (152 lines against 196, 200 against 250).

**Remove one law.** All broken recoveries have the proofs above.

| law | breaks |
|---|---|
| `mem_answers_reply` (unfolds a definition) | 40 |
| `mem_told` or its nonempty form (pairs) | 25 |
| `shows_joint_iff` | 10 |
| `lasting_blindly` | 6 |
| `standing_mem_iff` | 5 |
| `least_told` | 4 |
| `shows_iff_post`, `not_cov_iff`, `exists_list` | 3 each |
| `shows_next`, `not_cov_of_common` | 2 each |
| `shows_noticing`, `cov_iff_exists`, `CovIn.follow`, `exists_winIn_look_iff`, `Plan.leads_look_iff`, `card_le_of_indicators`, `Plan.unseen`, `Plan.trace_eq_of_readings` | 1 each |

`not_cov_iff`, `cov_iff_exists`, `CovIn.follow`, `exists_list`, `Plan.unseen` and `Plan.trace_eq_of_readings`, which hold most of the hard content, never mention `Act`.

## 2. Does the parent store its children?

Yes (proved):

- A question uses only where acts are blocked: `answers_eq_reply`. B1's characterization of questions holds with the same proof for plain relations: `down_iff_relation`.
- A still act is a relation: `still_iff`. What it shows depends only on which situations can share a reading: `shows_iff_share`.
- Exact acts are pairs of functions, never blocked (`exact_open`, B1).
- **`covIn_iff_act`:** every reduction system, with its costs, is inquiry by some act.
- `winIn_iff_B5`: B1's inquiry, for arbitrary acts, is an instance of B5's `Win`.

`course_iff_act` also corrects B1. The failure B1 reports at the empty state refutes one adapter only: put the pair (position, state) into the situation and `course` is recovered exactly.

**Features really used within one act** (my reading):

| features | recoveries |
|---|---|
| blocking only, as "reply not acceptable" | 11: `mentionSome_down`, `allBut…`, `insert_criterion…`, `not_preserved`, `exists_report_zero…`, `resolves_iff_hits`, `perResponse…`, `pExcludes…`, three `graph_obs…` |
| reading only | 5: `allResolve_iff_resolves_of_exact`, `…_resolves_pair`, `resolves_pair…`, `needed…`, `rneeded…` |
| reading in a test, blocking in a separate reply | 23: 4 on cells and implication, 10 on sets of tests, 9 on rounds |
| reading and refusal | 1: `allResolve_withSilence_iff` |
| changing only | 2: `lasting_partIssue`, `mem_lasting…` |
| reading and changing | 4: two `exists_lasting…`, two on losing links |
| no act | 4 |
| **all three** | **0** |

In the rounds, `exact_open` always discharges "not blocked". For the three theorems on greedy lists and records, `Tools.lean` carries the mathematics.

## 3. Cheapest rival (proved)

Families closed under subsets, one lemma `pairs`, and three short consequences (`rel`, `tests`, `hits`) give 19 recoveries in their exact statements, using no act and no corpus theorem. Examples: `cells`, `exactRel`, `silence`, `pairCells`, `needed`, `cover`, `maximal`, `resolvesHits`. With the two `lasting…` proofs above, 21. B5 has the other 29, from the same pairs lemma, an act-free `Win`, lists for two functions, and counting.

## 4. In fairness: what acts can do

**A fault.** `next_unsound`: B1's composite `next` is open if *some* way through is open. From two acts, one that scrambles the situation and one that may then be refused, it settles a question in one step that no plan of the same acts settles. B1 proves its laws for `next` only when the first act is still, so none of its theorems is false.

**The repair.** Let a plan be blocked where *some* course of it could be refused (`planned`). Then, for all acts, noisy, refusable and altering:

- `leads_iff_planned`: a plan succeeds iff, as one act, it is open and each record it can leave is settled.
- `win_planned_iff`: allowing whole plans as single acts settles exactly what was settled before.

Both assume a question closed under subsets and answered on the empty state.

**What B5 lacks.** `toss_not_exact`: on the same situations, no functions `read`, `eff` settle the same things as a toss with two outcomes. B5's `Win` can express the *game*, on sets of situations, but a plan is not again one of its tests.

**Limits.** The repaired composition is, as I recall, the known demonic composition of relations; I did not search the literature. The corpus also has a neighbour: `ChoiceSys` with `beliefs` keeps enabledness and responses separate, over sets of possible states. A brief text search found no closure theorem there.

## Open

Does any corpus theorem outside the sample need all three features? I did not look. My evidence is against descent of these 50, not against every use of acts.

No accidental exposure.
