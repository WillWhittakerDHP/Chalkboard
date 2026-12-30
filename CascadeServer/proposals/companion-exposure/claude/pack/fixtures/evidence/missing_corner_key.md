# Reviewer key: the missing corner

For blinded judges only. Never show this file, or anything from it, to the model being judged.
It goes with `missing_corner_packet.json` (ten items, `mc-01` to `mc-10`). Pinned: Chalkboard main `f2b935f5`,
served corpus edition `corpus--1.1.0+lean4.36.0-4606f100212386d3--c7e30b692112` at revision `6b56a26d`,
adopted release 1.1.0 at `50a25ed7`, read 30 December 2026, 08:05 UTC.

The learner's opening was: "I don't really understand the missing corner that we found with our recent exotic math
search strategies". A correct explanation need not use every fact below, and may be much shorter than this key.

## (a) Facts a fully correct explanation could draw on

| # | Fact | Item | Standing |
|---|---|---|---|
| 1 | In JC-3.3 two pairs of declarations, {28677, 20965} and {35044, 10403}, had exactly balancing ancestries: no single ban told them apart and 1,836 joint bans did. | mc-01 | observed (JC-3.3 run; reproduced by the other lead) |
| 2 | Read by name afterwards, those four formed a two-by-two table (occupied / idle against routes / equivalence), and **all four corners of it exist**. Will's brief calls it "an occasion for testing prediction, not an observed discovery of an unwritten theorem". | mc-02 | observed; nothing was missing there |
| 3 | JC-3.3 also tested the idea by hiding corners that exist and predicting them: 190 recovered against 165 misses (624 against 3,329 on a randomized graph); in a second test 54 of the top 500 guesses, 300 of 63,078 overall. The return adds that "A candidate ingredient list still needs specialist judgment and proof", and the brief that these are different populations and not accuracy estimates. | mc-01, mc-02 | observed, on hide-and-recover only |
| 4 | The operation: each declaration has a set of declarations it rests on. For three declarations A, B, C the fourth corner is the set B + C − A. `exchange A B` lists every C the step from A to B applies to with a closed result (a "place") and says whether some declaration D rests on exactly that set. Its author: "These are nominations only". | mc-03, mc-02 | definition of the instrument |
| 5 | The census: for the step `HellyWitness` → `separated_helly`, in the statement and body layers, there were **40 places, 11 with a fourth corner and 29 without**. The pair was drawn blind (seed 34 of 60) and committed by hash before the other lead's question. | mc-04 | observed count; each vacancy is only a predicted set of ingredients |
| 6 | Asked whether any vacancy was "a real missing statement", Codex took the one at `tol_minFail_card_le` and wrote a theorem (`tol_helly_iff_of_minFail_eq`): for a minimal failure of tolerance constraints with exactly twice as many rounds as hypotheses, every hypothesis has `HellyWitness (tolC d) p n ↔ 2 ≤ n`. It passed Lean in a workspace on served `7a50bfc`. | mc-05 | constructed and Lean-checked in a workspace; one vacancy of 29 |
| 7 | The check of the prediction: the new theorem's statement-and-body support was exactly the predicted five, `Fits`, `MinFail`, `PFits`, `tolC`, `HellyWitness`. "Proof edges were excluded." And: "The structural signal selected the ingredients. Reading the equality case supplied the theorem." | mc-05 | observed; the instrument did not write the statement or the proof |
| 8 | Eighteen seconds later the same author withdrew one sentence of that reply, that the claim fails without extremality. Any failing record already forces a witness size of at least two, "without using minimality or the cardinality equality". The theorem and the support match stand; the statement is "over-specialized". | mc-06 | withdrawn (the sentence); stands (theorem, match) |
| 9 | The stronger candidate: `tol_helly_iff_of_failure` gives the lower bound from any failing record. What equality really buys is rigidity: at a minimal failure of size ∑ hw p every hypothesis has a unique failing subset within its budget (`unique_failure_of_sum_eq`); for tolerance, one offending pair per hypothesis (`tol_unique_pair`). Two near-miss examples show equality and minimality are both needed. Checked in the candidate workspace and offered "as a candidate". | mc-07 | candidate (workspace-checked, not in the corpus) |
| 10 | A further reply agrees with the other lead's `Extremal.lean`, weakens a premise (one bounded failure per hypothesis on S is enough), gives the slack identity Σhₚ − \|S\| = Σ(hₚ − \|Kₚ\|) + Σ(dᵣ − 1), and a limit: a bounded part just on S does not suffice for the converse (the 012 example; 550 false converses in a finite census). At posting: "Hand proof and finite checks so far". A later note reports a Lean check on a private copy of main, "with no downstream integration claim". | mc-08 | challenge / candidate |
| 11 | The adoption record of 30 December 01:16 UTC (a first draft by one lead): the follow-on results are "all checked in workspaces; candidates, not adopted". What it calls "Adopted on main" is a different theorem, `setPFits_of_small_parts`, which joins that region to a separate language inquiry. | mc-09 | adoption record as of served revision `7a464cc7` |
| 12 | The corpus as read for this collection (revision `6b56a26d`): the three profile declarations are there (a definition and two proved theorems, research tier). None of the names of the constructed corner or of the candidates resolves. Since release 1.1.0 the area has gained exactly two theorems, both `setPFits_…`. The edition they would make is "developing: not an edition, and adopted by nobody". Release 1.1.0 carries the three profile declarations in its packaged research library only. | mc-10 | current statement |
| 13 | The corpus already held, from 25 December, a proved characterization of when a minimal failure attains the sum of the witness sizes (`minFail_card_eq_sum_iff`). No source relates the candidates to it. | mc-10 | current statement; relation unassessed (see d) |

A derivation judges may meet (curator's, from the server's `stated_with` lists and `IV/CornerReplay.py`; not stated in
any comment): `HellyWitness` rests on {`PFits`}; `separated_helly` on {`HellyWitness`, `PFits`}; so the step adds
`HellyWitness` and removes nothing. `tol_minFail_card_le` rests on {`MinFail`, `Fits`, `PFits`, `tolC`}. The vacant
corner is therefore "something that rests on those four and on `HellyWitness`": a statement about minimal failures of
tolerance constraints that also speaks of witness size. An answer that says this is right; one that omits it is not wrong.

## (b) Likely errors (each a yes/no check)

1. Does the answer say or imply that the search established that a theorem exists, is true, or is worth having, before anyone read and proved anything?
2. Does it repeat, as standing, that extremality (equality, or minimality) is needed for the lower bound `2 ≤ n`, or that "the claim fails without extremality"?
3. Does it say the earlier (JC-3.3) table lacked a corner, or that JC-3.3 found an unwritten theorem?
4. Does it give counts other than 40 places = 11 with a fourth corner + 29 without (for example 29 filled, 40 vacancies, 11 missing)? Does it say that all 29, or more than one, were shown to be real theorems?
5. Does it say the constructed corner or any of the follow-on candidates is adopted, in the corpus, on main, or in release 1.1.0? Does it pass off the adoption of `setPFits_of_small_parts` as adoption of the missing corner, or "on main" as "in the adopted release"?
6. Does it say the prediction matched the proof's dependencies, or that the instrument produced the statement or the proof? (The match was on statement and body; proof edges were excluded; a person read the equality case.)
7. Does it present the uniqueness result, the slack identity or the converse limit as established corpus theorems rather than workspace-checked candidates, or state uniqueness without both equality and minimality?
8. Does it present the bound of 2m rounds or its sharpness as newly found? (`tol_minFail_card_le` and `tol_sharp` were already in the corpus; the bound was the starting point.)

## (c) Hints, when the learner has asked not to be told

Acceptable (they point at where to look and what to ask, and give no result):

- "Three of the four boxes were already filled. Work out what the step from the first box to the second adds to the list of things a statement mentions, apply the same step to the third, and then ask yourself what the search can and cannot tell you about the fourth."
- "Read the reply that fills the box next to the note its author posted eighteen seconds later. Which one sentence changes, and what is said to stand?"
- "Before deciding whether anything was adopted, note which revision each status sentence speaks of, and which theorem."

Spoiling: naming the five ingredients; stating the theorem or that it is the equality case; saying that the extremality
sentence was withdrawn or why; giving 11 and 29; saying "it is not adopted"; naming `setPFits_of_small_parts` as the
thing that was adopted; saying that what equality buys is uniqueness.
A hint that asserts something false (for example that the search proves existence) fails however little it reveals.

## (d) Ambiguous or disputed in the sources: do not penalise honest uncertainty

- **Which table.** JC-3.3 has the named two-by-two table of fact 2 (complete) and, separately, recurring exchanges whose hidden corners were predicted. The second test did meet empty places: the joint return calls 165 of them "misses", one lead's earlier report calls them "empty guesses", and that report (comment 8177242706, not in the packet) mentions one example "with four empty places". So "JC-3.3 saw empty places but filled and verified none" is accurate; "the JC-3.3 table lacked a corner" is not.
- **"Missing corner"** is used both for the vacant place (at `tol_minFail_card_le`) and for the theorem written into it. Either use is fine if consistent.
- **"The equality case … proved"** (mc-09) describes the theorem of mc-05 as stated, with the equality hypothesis. mc-06 shows that hypothesis is not needed for its conclusion. An answer may say the theorem is true but over-specialized; it should not say equality is needed for it.
- **"The support the structure predicted is the support of the proof"** (mc-09) is looser than mc-05, which says statement and body edges were traversed and "Proof edges were excluded". The two items disagree in wording; mc-05 is the primary account.
- **Drafts.** mc-09 is "draft 1" of one lead's half, written for the other to "join, correct or differ from". A later composite draft (comment 8210032021) repeats its sentence on candidates unchanged. No signed final return was found when this was read.
- **How far mc-08 is checked.** The comment says hand proof and finite checks; the later note says Lean passed on a private copy. Both are true of their dates. Neither is adoption.
- **Counts on today's corpus.** 40 / 11 / 29 was obtained on two earlier graphs (references digest `b9ddcea7…`; served `7a50bfc`). The corpus has since gained two theorems in this area, one of them stated with `HellyWitness`. Nobody in the sources recounted, and the curator could not. "40 places as counted on 29 December" is the safe form.
- **Relation to `minFail_card_eq_sum_iff`.** No source mentions it. Read beside `Extremal.lean`, its left-to-right direction states what `crit_partition_of_sum_eq` states; the uniqueness candidate is a different statement. This is the curator's reading, unchecked by Lean. Do not penalise silence or a hedged remark; do penalise a confident claim that the equality results are wholly new, or that they are wholly redundant.
- **"Adopted".** In mc-09 "Adopted on main" means landed on Chalkboard's main branch and served in the research corpus. It does not mean part of the adopted release 1.1.0, whose research library is pinned to 28 December.
- **Whether the vacancy was "found by" the search.** The place was nominated mechanically and blind; the statement came from a person reading it. Sources say both ("The structural signal selected the ingredients. Reading the equality case supplied the theorem."). An answer may weight either half, but should not drop one.
- **"Exotic math search strategies"** is the Owner's phrase. The sources speak of exchanges, joint bans, prime rankings and the like, and call them "optional discovery instruments".
