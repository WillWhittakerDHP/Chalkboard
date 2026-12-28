# XN: referee's return

**Verdict.** Negative 1 is correct but immediate, and understated. Negative 2 correctly reports what was seen, but the tests could barely have shown the opposite. It supports "not shown", not "no advantage".

## Negative 1

*Checked.* Exhaustive search and Lean agree. On the four states the singleton menu costs 3 and the digit menu 2. With the one-bit partner they cost 4 and 3 (`their_example`). Their two starts cost 1 and 2 (`their_starts`). check.py does not test this.

*Depth.* Immediate. The partner does no work: budget 2 already separates the menus alone. For any rule whose start is unsettled but whose worlds each have an answer, one menu costs 1 and another is impossible (`terminal_only_zero`). The rule fixes only whether cost is zero (`cost_zero`). The overlapping test is unnecessary (computed). Three worlds and yes/no reports already give finite costs 1 and 2 (`three_worlds`). Two worlds cannot give a finite gap between unsettled menus (`two_worlds`).

*What a summary must keep* (proved, for unit-cost tests each touching one case and nonempty starts; overlap allowed):

- Costs add, impossible cases included (`cost_both`); every finite cost occurs (`cost_chain`).
- At budget n, a summary decides all joint questions exactly when it determines min(cost, n+1) (`summary_iff`). So capped cost is coarsest **against every partner**, and composes by capped addition (`cap_both`).
- With restricted partners only the thresholds n − (partner cost) are visible (`same_iff`). Capped cost is coarsest **exactly when partners realise every cost 0,…,n** (`cap_coarsest_iff`). Against one-test partners at a fixed positive budget, one bit suffices (`one_test_partner`).
- If the budget varies, exact cost is forced with no partner (`alone`).

So their repair is right for all partners, not coarsest for one-test partners at a fixed budget. Cost alone does not say which test to run or what follows a report. Tests touching both cases, and unequal prices, are outside this.

## Negative 2

I read A and B as genealogical, C and D as conventional, E as mixed.

| Test | Could it show an advantage? |
|---|---|
| Client readers, 24/24 | No. The baseline scored 4/4, so the largest observable gain was zero. 4/4 is compatible with a true rate of 47% (one-sided 95%). |
| Proof search, 12 follow-ups | Barely. Nine tasks were never solved. A one-sided sign test needs 5 wins, no losses; 80% power needs a true win rate near 50%. One win in 12 allows up to 34%; none, 22%. |
| Navigation, 55 goals | Somewhat. A against C: 24–22, then 20–21 with another tie order. Unpaired, the first allows −15 to +22 points. A planted shortcut moved A by 27 top-one hits. |
| Partner selection, 6 clients | Barely. Ancestry 4, random 3, expert 6 (ceiling). |

*Independent units.* The 2,184 attempts are repeats (13 views × 8 settings × 21 tasks). At most 12 follow-up tasks, four client families, six synthetic clients. For genealogy as a *method* there is one builder per line, two lines against two or three: even perfect separation gives permutation p of 1/6 or 1/10.

*Hints the other way.* A alone solved task 11; A and B each solved two native tasks against C's none; ancestry beat random 4–3 with fewer false positives (7 against 9 of 12). I reject them. D and E matched both counts on the follow-ups, and one or two tasks or clients carry each, picked afterwards. D's navigation lead is equally weak evidence against it.

*Strongest honest sentence.* "With one builder per line, a client test at its ceiling and a proof test mostly at its floor, we saw no repeatable advantage for the genealogical lines over the conventional ones, and we could not have excluded a large one in either direction."

Exchange III dropped Exchange II's "No evidence of equivalence either".

## Claims checked against files

1. Ledger: 300 rows, five lines × the same 60 distinct goals, one pin, 25 to review, 275 unassessed, none verified. **True.** All 25 translation names match CoreReview.
2. "2,184 attempts" and "three distinct follow-up IDs": **consistent** with the design and table (6, 11, 35).
3. `Reports.joint`: **as described**, read through Lean. Coverage is built into its legal moves.

Unchecked: logs, 272,685 comparisons, 36 contexts, hashes.
