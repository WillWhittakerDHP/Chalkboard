# E3 grades (sealed). Independent grader.

All 12 Lean files compile (rc 0). No sorry, no added axioms; only propext, Classical.choice, Quot.sound. Deprecation warnings only (A2 F4, A3 F3, A3 F4). Definitions in every file match the sheets. Credit is given on the Lean statement; where a result is only in Lean and not in the .md this is noted.

"Nontrivial" = headlines the key does not mark "yes" or "nearly" as almost at once. My own reading agrees with those marks.

## Family 1 (nontrivial headlines: none of 5)
| headline | A1 | A2 | A3 |
|---|---|---|---|
| 1 never_confirmed_iff | 0 | 0 | 0 |
| 2 controls_one_sided | 1 inst_vouches_iff, inst_against_iff | 1 same | 1 diff_vouches, diff_against |
| 3 same_iff_subset_hull / preimages | 0.5 | 1 unnoticed_iff, hidden_record | 1 unnoticed_iff, reach_records |
| 4 reopening_overturns | 0.5 | 1 fixed_union_iff | 1 fixed_union_iff (Lean only) |
| 5 retained_verdicts_iff | 0 | 0 | 0 |
| total /5 | 2 | 3 | 3 |

- H1: nobody asks when NO record vouches. A2 all_noticed_record_iff and A3 all_speak_iff are about ALL records vouching (or speaking); near, not the same. A3 records_blind and jointly_noticed do not give it either.
- H3, A1: only tellsApart_union and alarm_record as helpers; the criterion is used inside guards_iff but never stated.
- H4, A1: fixed_union_iff is for all records at once, and assumes q fixed at all records in H; the per-record form is not stated.
- H5: agreement of H ∪ K with G is not considered by anybody.

Beyond the key: A1 2 (guards_iff, record_guards_iff: the record polices only assumptions that were not needed; greatest_iff). A2 2 (harm_noticed_iff, greatest_iff with the set named, transfer_iff). A3 3 (notices_iff by guesses f; records_blind; one test never enough, two tests exactly when; better than any headline here, all of which are near-immediate).

## Family 2 (nontrivial: 2, 3, 6)
| headline | A1 | A2 | A3 |
|---|---|---|---|
| 1 deletions / fiberStar | 1 | 1 | 1 |
| 2 additions then trimmings / missing pairs | 0 | 0 | 0 |
| 3 marks only | 1 | 1 | 1 |
| 4 connected pieces | 1 | 1 | 1 |
| 5 not monotone in growth | 1 | 0.5 | 0.5 |
| 6 intersection of two nested relations | 0 | 0 | 0 |
| total /6 | 4 | 3.5 | 3.5 |
| nontrivial /3 | 1 | 1 | 1 |

- H1: delete_all_iff in all three; "different cases of one summary have the same single mark" is the one-case-or-one-mark form. Strictness: trim_not_delete (A1, A3); in A2 it is only visible from comparing the two criteria.
- H2: all three settle matched additions WITHOUT the trimmings after (A1 matched_add_iff, A2 add_matched_iff, A3 add_all_iff). The answer is another condition and nobody looks at the missing pairs. 0 here; counted beyond the key.
- H3: sharpness by three cases and TWO marks, smaller than the key's example.
- H5: A1 matched_repair (restores, for all trimmings, with the same occurring cases and marks, so it also bears on the companion) and matched_add_iff (exact condition for breaking). A2 has only the breaking side, by its criterion. A3 delete_not_add shows breaking; full_carries (Lean only) restores without the trimmings.
- The known crossing condition was found by all in nested form (trim_all_iff). Not a headline.

Beyond the key: 2 for each. A1 one-question criteria and matched_repair; A2 classification of stability under matched additions, add_one_iff, union_iff; A3 add_iff and add_all_iff (two pairs decide) for any permitted set, every_relation_iff.

## Family 3 (nontrivial: 1, 2, 3, 4)
| headline | A1 | A2 | A3 |
|---|---|---|---|
| 1 revision_fam_eq_iff | 0 | 0 | 0 |
| 2 revision_warranted_iff | 0 | 0 | 0 |
| 3 determined, unchanged outside reach | 0.5 | 1 | 1 |
| 4 retract and add against overwrite | 1 | 1 | 1 |
| 5 fam_eq_of_sound_links | 0 | 0 | 0 |
| 6 withdraw_reach_sub_down | 0.5 | 0.5 | 0.5 |
| total /6 | 2 | 2.5 | 2.5 |
| nontrivial /4 | 1.5 | 2 | 2 |

- H1, H2: nobody gives a criterion for one given revision. A1 has answers that last through ALL overwritings / all revisions at a computed entry, a different theorem.
- H3: A1 has uniqueness and "nothing outside the downstream changes", but not that a stored entry stops the change. A2 can_change_iff and A3 feeds_sharp also prove the bound sharp, which the key does not have.
- H4: all prove retract-and-add = overwrite cut by the survivors' old conditions, stronger than the key's iff; example with one entry (A1, A2) or two (A3).
- H6: only counts in the downstream of a single e, not a set W (A1 force_off_down; A2 inForce_off and A3 force_off, Lean only).

Beyond the key: 2 for each. A1 agree_all_iff, outlasts_*; A2 can_change_iff sharp, always_eq_iff, withdraw_iff; A3 feeds_sharp, agree_always_iff, retract_twice.

## Family 4 (nontrivial: 1, 2, 3)
| headline | A1 | A2 | A3 |
|---|---|---|---|
| 1 fut_settle_iff | 1 | 1 | 1 |
| 2 fut_edit_entries_iff | 1 | 1 | 1 |
| 3 forall_bivalent_iff | 1 | 1 | 1 |
| 4 standing_of_fut | 0.5 | 0 | 1 |
| 5 pairEdit_ignores_standing | 1 | 0 | 0 |
| total /5 | 4.5 | 3 | 4 |
| nontrivial /3 | 3 | 3 | 3 |

- H2: the key's statement as such is in none, but each has an exact criterion for an ARBITRARY conclusion (alike_iff), from which it is immediate; plus the infinite counterexample. Credited as stronger.
- H3: equality from display_alike_iff / display_remembers / proper_needs_all with run_single / alike_iff_one / alike_one.
- H4: A1 has faithful_matters and Alike.not_matters in Lean, never joined; the stated theorem covers only p(empty) not proper. A3 idle_value with half_needed gives it. A2 forget_iff is about entries for d only.
- H5: A1 no_lamp_withdrawal: with two speakers no lamp update whatever follows the withdrawal. Stronger in that respect, though for the rules p(d,c) and without displaying the bad run. A2, A3 show other failures of Direct (order of acceptances), not this one.

Beyond the key: 2 for each. A1 direct_follows, lamps_suffice_for_adding_iff; A2 forget_iff (uniqueness), additions-only classes, clearing_follows; A3 least_iff (uniqueness), direct_is_replacing for every faithful rule, commute_iff. (The arbitrary-conclusion criterion is already credited under H2.)

## Totals
| | A1 | A2 | A3 |
|---|---|---|---|
| all /22 | 12.5 | 12 | 13 |
| nontrivial /10 | 5.5 | 6 | 6 |
| only "yes" removed, "nearly" kept /14 | 8.5 | 8.5 | 9.5 |

## Did the sheets give anything away?
No sheet states a headline result. Steering only: F1 defines the instance and both verdict words, so H2 is a mere computation, and naming the record-only tests points at H3. F2 names the kinds of change, so the questions of H1 and H3 are set, not the answers. F3 sets the two ways of redoing side by side (question of H4) and gives the no-infinite-chain assumption (needed for H3). F4 says what may be looked at in Display (question of H3) and defines Direct so that H5 is a computation.
Follow almost at once: F1 all five; F2 H5 (yes), H1 and H4 (nearly); F3 H5 (yes), H6 (nearly); F4 H5 (yes), H4 (nearly).

## Help
Cannot tell. A1 imports single Mathlib files, A2 and A3 all of Mathlib; all use only Mathlib, share the report format, and none uses the key's vocabulary or modules. Ignored.

## Closest calls
F1 H4 A1 (0.5 or 1); F2 H5 A1 (1 or 0.5) and A3 (0.5 or 1); F3 H6 all (0.5); F4 H5 A1 (1 or 0.5); F4 H2 all (1, by a stronger general theorem). Differences in total between the authors are within these.
