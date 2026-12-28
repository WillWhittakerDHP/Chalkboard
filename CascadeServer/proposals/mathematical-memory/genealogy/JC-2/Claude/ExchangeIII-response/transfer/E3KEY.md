# E3 key (sealed). Set T.

Headline results per family, most important first, in the words of the sheet.

## Family 1

Vocabulary: course, record, value, background G, kept part H, put back K, arises, fixed, vouches for, speaks against, test, meets, tells apart. Namespace P = Cascade.Inquiry.Exclusion.

1. P.never_confirmed_iff (companions: P.exists_unconfirmed, P.equal_images_confirm). No record arising in H vouches for the assumption iff every record arising in H also arises in G \ H. Having the same records arise in H and in G is not enough for this (three courses); if H differs from G it gives only that SOME record arising in H does not vouch.
   Almost at once: yes.
2. P.controls_one_sided. In the instance with B not all of δ: no record E vouches for the assumption, and E speaks against it iff E contains a difference outside B.
   Almost at once: yes (take D = δ; take D = E).
3. P.same_iff_subset_hull and P.same_preimages_iff. For H inside G, S does not tell H from G iff, for every course of G, every test of S containing it is met by H. For the tests that look only at the record: iff the same records arise in H and in G.
   Almost at once: yes.
4. P.reopening_overturns, with P.not_determinedAt_union_iff. Let t arise in H and q be fixed at t in H. Then q is not fixed at t in H ∪ K iff K has a course with record t and another value than H gives. If q is not fixed at t in G, some dropped course has record t and another value.
   Almost at once: yes.
5. P.retained_verdicts_iff. H ∪ K and G agree on whether q is fixed, at every record arising in H where q is fixed in H, iff at each such record K has a course with that record and another value exactly when G has one.
   Almost at once: yes, from 4.

## Family 2

Vocabulary: case, mark, R, summary s, matched, question q, settle, carries over, trimming, deleting, adding. Namespace P = Cascade.Inquiry.EvidenceRestriction.StableDescent. B has at least two elements throughout.
Known outside the sealed modules (not a headline): every q carries over after every two-sided trimming iff, for pairs (x,y), (x',y') of R with s(x)=s(x'), (x,y') or (x',y) is in R ("crossing condition"; P.descent_all_targets_iff_fiberFerrers).

1. P.descent_all_subrelations_iff_fiberStar (with P.fiberStar_iff). Every q carries over after every deletion iff any two pairs of R whose cases have the same summary share their case or share their mark; equivalently, over each summary value all pairs have one case or all have one mark. Strictly stronger than the crossing condition (P.FiberStar.fiberFerrers, P.E2_not_fiberStar).
   Almost at once: nearly, once the condition is guessed (keep just two pairs); the "one case or one mark" form needs a small argument.
2. P.descent_all_growths_iff_fiberStar. Let (s,t) be matched to R. After every addition that keeps it matched, and every trimming after that, every q carries over iff the MISSING pairs with s(x)=t(y) have the property of 1 over each summary value.
   Almost at once: no.
3. P.Counterexamples.descentStableW_all_iff (sharpness: P.Counterexamples.Tri_oneSided_not_rectangle). Every q carries over after every trimming by marks only iff any two marks that occur with cases of the same summary occur together with one common case (of any summary). Weaker than the crossing condition: three cases, three marks, each case with two of the marks, constant summary.
   Almost at once: no, short proof.
4. P.descent_unrestricted_iff_retainsComp. In R itself every q carries over iff any two occurring cases with the same summary are joined by a chain of pairs of R (same connected piece of the two-sided graph).
   Almost at once: nearly; use the piece of a case as the question.
5. P.descent_not_monotone_in_growth (companion: P.no_range_criterion_for_stableDescent). For all q and all trimmings, adding pairs can break carrying over and can restore it: constant summary, 2 by 2 table: one pair good, diagonal bad, full table good. Companion: the sets of occurring cases and marks do not decide it.
   Almost at once: yes, a finite check.
6. P.FiberFerrers.ferrersInter_two (without matching: P.FiberFerrers.ferrersInter, as many relations as summary values). If (s,t) is matched to R and every q carries over after every trimming, R is the intersection of two relations each of whose rows are nested (of any two rows one contains the other).
   Almost at once: no.

## Family 3

Vocabulary: situation, M_0, entry, support, rests directly, downstream, count, content, reading, condition, in force, family, warranted, stored, computed, revision at e, overwrite, retract and add. Namespaces: P = Cascade.Histories.Edits, Q = Cascade.Histories.Edits.CorrectionReach. "Reached from e": e itself, or joined to e by a chain of direct restings whose entries other than e are all computed.

1. Q.revision_fam_eq_iff (general form: Q.fam_eq_iff_of_agree_off). A revision at e leaves the family unchanged iff (i) the old family satisfies the new condition of each entry now in force that is reached from e or was not in force before, and (ii) the new family satisfies the old condition of each entry formerly in force that is reached from e or is no longer in force.
   Almost at once: the general form nearly; the revision form needs 3.
2. Q.revision_warranted_iff (general form: Q.warranted_iff_of_agree_off). An answer warranted before a revision at e is warranted after it iff it is right in every situation of the new family that violates the old condition of some entry formerly in force that is reached from e or no longer in force.
   Almost at once: same remark as 1.
3. Q.consistent_outside_reach, with Q.determined and Q.computed_eq_tcorrect. There is exactly one assignment of contents fitting the stored contents and the rules, and a change of what is stored at e changes contents only at entries reached from e; a stored entry stops the change.
   Almost at once: no, induction along resting.
4. Q.withdraw_fresh_fam_eq_iff (with Q.withdraw_fresh_eq_iff; example Cascade.Histories.Edits.Examples.ThreeAlternatives.fresh_differs). Retract and add gives the same family as overwrite iff the family after overwrite satisfies the old condition of every downstream entry still in force after the retraction (through supports outside the downstream). They leave the same old entries in force iff no downstream entry survives. They can differ: one entry supported by {0} or by {1}.
   Almost at once: no.
5. P.fam_eq_of_sound_links (with P.fam_eq_famOf). If for every support, the situations of M_0 that satisfy the conditions of all its members satisfy the condition of the supported entry, the family is given by the entries with positive count alone.
   Almost at once: yes, by induction on being in force.
6. Q.withdraw_reach_sub_down. If setting the counts of a set W to zero puts an entry out of force, that entry is downstream of some member of W.
   Almost at once: nearly, by the same induction.

## Family 4

Vocabulary: entry, current set E, edit, conclusion A, alike from now on, speaker, lamps L_1 and L_0, proper, opposed, Display, Rule p, faithful, p(d,c), Direct. Namespace P = Cascade.Language.GapCodes. not-d is the other value.

1. P.fut_settle_iff. For the rule p(d,c): if c is not d, two current sets are alike from now on iff they have the same entries of value not-d; if c = d, iff they are equal.
   Almost at once: no; short from 2.
2. P.fut_edit_entries_iff (half: P.standing_of_edit). Let A depend only on the entries in a set R, and let each entry of R make a difference to A beside some set of others. Then E and E' are alike from now on for A iff they have the same entries in R.
   Almost at once: no, short (one edit that removes all but one entry and sets the others).
3. P.forall_bivalent_iff. In Display, knowing after each single edit only whether the state is proper already separates any two different current sets.
   Almost at once: no, short from 2.
4. P.standing_of_fut. For any faithful p that puts exactly L_d on at the empty set, whatever it does with opposed sets, two sets alike from now on have the same entries of value not-d.
   Almost at once: nearly, once 2 is known.
5. P.pairEdit_ignores_standing. In Direct: two speakers' entries of value not-d are accepted and one is taken back. The lamps then show L_d, although an entry of value not-d is still current and every faithful rule shows L_(not-d).
   Almost at once: yes, by computation.
