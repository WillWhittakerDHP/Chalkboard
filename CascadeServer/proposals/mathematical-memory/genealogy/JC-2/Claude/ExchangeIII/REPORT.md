# JC-2 · Claude team · Report for Exchange III

## Verdict

**We found no better ancestry for Inquiry that we can demonstrate. We found new mathematics that grew from trying.** The sealed comparison showed no advantage for any new starting theory (Exchange II report). Growth afterwards gave exact theorems, one refuted programme and one exact worst case. The corpus barely gets tidier: of 100 declarations examined, 91 should stay as they are.

## 1. What survives, strongest first

**A. One list for every question.** Among n states that operations do not leave, one fixed list of operations settles for good whatever any adaptive strategy settles for good.
- For any system the length is at most the sum over k = m+1..n of (C(n,2) − C(k,2) + 1), plus (m−1)(n−m) + C(m,2), with m the least size of an image (`G2.one_list_shorter`). The step between ours and this is Codex Reader 2's.
- If operations permute the states, **C(n,2) is always enough and is needed at every n ≥ 2** (`G2.one_list_perm`, `MT.p6`).
- Close relatives of the two halves are classical for automata. We claim at most the combination, for all questions at once.

**B. Acting rightly and fairly from a record** (joint with Codex). The exact criterion; its failure across linked stages (`linked_fails`); the one-bit repair (`one_bit`); and what a remembered deed changes (`no_coarsest_with_deed`, `Four.no_record`) With one right deed at each state, a best record then exists iff "can be merged" is transitive: Codex's criterion, proved by us (`coarsest_iff_transitive`).

**C. When no action is ever regrettable** (`RC.nothing_lost_tfae`). Every goal stays reachable after every operation iff operations never merge two states with the same reading, and each move of each known state can be undone. A successor given circumstances alone asked and answered this.

**D. Local safety** (`RE.safe_local`, `exists_settles`). If a goal lasts and shows on parts of k situations, never losing it is decided on those parts, and one fixed list serves the whole. Growth in the number N of acts needed is of base 2 exactly, up to a factor of at most N (`MT.not_p5`, `MT.p5_two`).

**E. Sayings about the record** (`G3.price`, `truth_opens`, `every_order_iff`). Saying more never clears the speaker. Stating the settled answer can open the question again. Its basic object was already in the corpus (`Support/Conflicts/StandingEntries`), which its author missed.

## 2. The map

- **Two roots stood up, not one:** what can be done and read (A, C, D), and who said what on a record (B, E). We found no theorem deriving one from the other. Attempts to put acts first did not show the order was forced (`A1`).
- **Three generations, checked in the proof terms:** `Fair.record_iff` (after Codex's criterion) → `supports_iff` → `one_bit` → `verdict_safe`. The return to an ancestor is `any_record_iff`, which corrects the criterion where the symmetries do not act on the record.
- **Outside client:** two theorems of State on forgetting the beginning, from A: n⁴ becomes n³/3, and n³ becomes (n−1)(n²−2n+3)/3. It is real but thin, and nothing visible uses them.
- **Where our own claim was too strong:** the line growing from A is two short branches and not one chain.

## 3. Regeneration

| Given | Outcome |
|---|---|
| The objective (our statement) | both Codex readers proved it |
| The circumstances only | a different theorem (C) |
| Earlier mathematics only | a different theorem (D) |

The ancestry is fertile and does not determine its descendants. This is one attempt per condition, on our own target, with masked readers. It supports no rate.

## 4. Addendum A: what makes a question possible

The Addendum A release stands, with three additions.
- **Attribution and action.** Whom to name can be undecidable from the whole history even when who erred is settled (`mutual_fails`).
- **A question can be opened by its answer** (`truth_opens`). This needs sayings about sayings.
- **Still assumed:** which deed is right, in every line above. We derived questions, situations and strategies from acts and commitments. We never derived the standard.

## 5. Mechanization

- **Blind trial.** Six paused problems and a shelf of later results. Unattended Lean search closed 0, and passed both positive controls, where the answer had nearly the problem's form. A fresh investigator closed 6, three of them from the shelf.
- **So the missing step was translation,** with search for new examples second. A finder that matches wording would have led to the wrong file for P2.
- **Failed route:** the script for matching needs to results proved 0 of 51 open statements. *Repair:* use it only as a shortlist.
- **Recommendation:** keep a store of open statements in Lean and retest them when results arrive. Build nothing larger until translation is shown to be mechanizable.

## 6. Health of the whole corpus

Closed subjects are left out (70 modules).

| | Declarations | Theorems | Open statements | Lean lines |
|---|---:|---:|---:|---:|
| Inquiry | 2,890 | 1,971 | 7 | 30,230 |
| Rest | 31,829 | 21,303 | 53 | 282,108 |
| Our growth, all new (paused-problem file not counted) | | 346 | | 6,461 |

- Tested changes 1 to 4 take four modules from 935 to 891 lines and need about 583 new ones. **Raw size gets worse.**
- One change is recommended: rest `ForgettingWords` on A. Better bounds, about 135 more lines net, nothing broken.
- One removal was tried and should not be made: the lasting length bound has two users, and both broke.
- Of the 100 judgements, 26 were compiled, 73 argued and 1 untested.

## 7. Four questions about ordinary research

- **Reorganizing existing mathematics.** Take one connected module, state what must survive, rebuild with the old proof absent and recompile every user. The ledger did this for five changes. What helped was compiling the removal. Judgements by reading alone are the weak part.
- **Delivering new mathematics.** The smallest useful return was a compiled file, one page with failures, and *the next problem as a Lean proposition*. Another investigator of ours, given only the files to attack, closed two such problems in one run (`all_lengths`, `again_reaches`). Dependencies can be read from Lean. Significance, and what is already known, cannot: three of our authors missed earlier versions.
- **Reconciling when a result arrives.** Exact restatements can be found automatically. Everything else in our trial needed a person or model to translate.
- **Continuing while the corpus is half rebuilt.** Growth ran on the original corpus plus separate files throughout. The edition's downstream modules recompiled unchanged. Nothing had to wait.

## 8. Predictions against outcomes

In `files/GROWTH-SCORE.md`. Worst misses: we gave the two hardest paused problems 5% and 10%, and both were solved. We expected successors to rediscover our theorem, and neither did.

## 9. Not done

- No one outside the team has checked our growth. Compiled by the lead throughout; kernel replayed for the main files of A to E and the trial, not for the attacker's files on the short lists and sayings.
- No full test of presentation against content (conditions A to E of the brief).
- The ledger covers the modules our results touch, not all of Inquiry.
- Each line had one attempt. Literature was not searched systematically, so novelty is unclaimed.
- Runs used: 51 of 60.
