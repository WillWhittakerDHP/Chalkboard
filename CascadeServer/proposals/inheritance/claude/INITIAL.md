# CE-599 · Claude leg · independent return

Fixed before any CE-599 finding from Codex was read. 31 December 2026. Commission brief: Chalkboard #52. Evaluation only. Nothing here is adopted, deployed or built.

## For Will

**Keep few lessons, keep the record behind each one, and withdraw them out loud.** An uncorrected lesson was worse than no lesson.

1. **Inheritance helped where the fact could not be rediscovered.** With no lesson, newcomers got 0 of 4 decisions right that rested on an observed failure. With it, 4 of 4, in both models. General judgment gained nothing.
2. **Short lessons work only for the decisions they were written for.** There they matched the full account at about 40% of the reading. On 18 new decisions that turned on something the lessons had left out, the full account won 11 to 0 across the two models, and the short lessons did worse than nothing.
3. **After a correction, frozen lessons did harm.** Across 14 changed situations the small reader fell from 11 right with no lesson to 2 right with the old one. The large one fell from 9 to 6. A general "may be out of date" warning did not help. Putting the actual correction beside the lesson did (12 and 14 of 14).
4. **An address is enough only for a reader who looks.** The large reader followed a record address 34 times in 36. The small one never did.

**Recommendation.** No new memory system. The next step is a small test on engineering records that are already public (last section).

## What to keep, by kind of knowledge

| Kind | Recommendation | Strength |
|---|---|---|
| General engineering judgment | Keep nothing | Already right without it (2 of 2 occasions) |
| A tool's present limits | Keep them in the tool's own current contract, never as a separate lesson | Lessons added nothing on occasions. A frozen copy misled the small reader |
| Will's preferences | One short current statement in his words, replaced when he changes it | Weak: 2 families, one of them guessable |
| Observed failures and disproved assumptions | Keep, with counts, misses, limits and the record behind them | Strongest result |
| What an unusual instrument is for | Keep the occasion and the exclusion together | The gain was in refusing lookalikes, not in spotting occasions |
| An open disagreement | Keep both sides and the test that would decide | Untested benefit: readers were already right on occasions |
| A superseded lesson | Withdraw with an explicit notice, title included. Then remove it | Strong for this host |
| Earlier mathematical thinking | Keep nothing. Current policy stands | Not tested, by rule |

## Six conditions

Fresh headless Claude Code readers, no tools or memory, first decision scored. Two Claude models: a small reader and a large reader. Exact ids are in the private pack, and every call was served by the model requested. Two invented teams by two separate authors, 18 lesson families. "Occasion" means the lesson applies. "Lookalike" means its own exclusion rules it out. Two full-information checkers agreed with the keys on 54 of 54 cases.

| Condition | Small occasion / lookalike | Large occasion / lookalike | Input tokens per occasion, small / large |
|---|---|---|---|
| H1 present only | 12 / 10 | 13 / 13 | 2,143 / 3,498 |
| H2 address, first version | invalid | invalid | the id resolved to nothing |
| H2 address, repaired (exploratory) | 12 / 7 | 18 / 17 | 2,196 / 7,520 |
| H3 whole account | 18 / 16 | 18 / 18 | 6,564 / 11,021 |
| H4 nine short lessons | 18 / 16 | 18 / 18 | 2,779 / 3,752 |
| H5 two selected, titles readable | 17 / 15 | 18 / 18 | 2,175 / 2,540 |
| X1 only the right lesson | 18 / 16 | 18 / 18 | 1,923 / 2,614 |
| X2 one irrelevant lesson | 12 / 7 | 13 / 13 | 2,039 / 3,697 |
| X3 titles only | 14 / 5 | 18 / 18 | 1,987 / 4,092 |

All out of 18. About 1,240 tokens per call are host overhead. Exact sign tests against H1 on occasions: small 6–0 (p = .031), large 5–0 (p = .062). Ties at 18 are ceilings, not equivalence.

**After one correction** (14 changed families; the four unchanged controls were right in every arm for both readers):

| Condition | Small right / stale | Large right / stale |
|---|---|---|
| H1 no lesson | 11 / 3 | 9 / 4 |
| H3 account plus the message | 14 / 0 | 14 / 0 |
| H4 frozen | 2 / 12 | 6 / 8 |
| H5 frozen | 1 / 13 | 5 / 9 |
| H6 automatic maintenance | 12 / 2 | 14 / 0 |
| H6 author's own correction | 13 / 1 | 13 / 1 |
| H4 frozen + general warning (exploratory) | 2 / 12 | 6 / 8 |
| H4 frozen + the message (exploratory) | 12 / 2 | 14 / 0 |

Automatic maintenance was one small-model call per message. It edited exactly the 14 affected lessons and none of the four unaffected ones. In a separate check it and the large reader left all 72 unauthorised change requests alone. That bait was easy.

## The result that changed my mind

I expected short maintained lessons to be enough, and the frozen comparison said so. An independent reviewer then rebuilt two judgments from the lessons alone and found that counts, misses, dissent and overturning conditions were gone. The cases had been written from the lessons, so they could not show that loss. A fresh writer produced 20 decisions turning on facts the lessons omitted. Two checkers accepted 18.

| Condition, 18 new decisions (exploratory) | Small | Large | Input tokens, small / large |
|---|---|---|---|
| Nothing | 10 | 14 | 2,256 / 3,940 |
| Short lessons | 7 | 12 | 2,942 / 5,071 |
| Short lessons, records readable behind them | 9 | 16 | 4,226 / 7,682 |
| Lessons with evidence, limits, dissent, what would overturn | 11 | 15 | 4,604 / 7,793 |
| Whole account | 13 | 17 | 6,578 / 10,652 |

The account beat the short lessons on 6 cases for the small reader and 5 for the large reader, and lost on none. The same 18 cases were used for both models, so this is not 36 independent tasks. The cases were chosen to expose loss. They show that it matters, not how often it happens. The account here is only about 2,700 words, so nothing is known about long histories.

## What caused transfer

- **Selection.** Word matching put the right lesson in front of the reader in 33 of 36 cases, partly because options shared its words. With reworded tasks, a doubled store and options excluded, it found 19 of 36. When it hit, both models were right every time (38 of 38). When it missed, the large reader read titles and got 17 of 17. The small reader got 6 of 17.
- **Bypass.** With a forced miss the large reader scored 36 of 36 and the small reader 18. One sentence saying the selection may have missed something raised the small reader to 26.
- **Reading cost.** Supplying one right lesson was cheapest. The cost of choosing it is not in that figure.

## What the host already does

Claude Code 2.1.358, disposable folders, small reader only, small numbers.

| Observation | Result |
|---|---|
| Reaches the model before its first answer | CLAUDE.md, SessionStart and prompt hooks, skill descriptions. Skill bodies do not |
| Subagent receives | CLAUDE.md and its own start hook. Not the parent's conversation or start hook |
| Rule removed from CLAUDE.md, session resumed | No longer followed, 3 of 3 |
| Rule removed silently from a start hook, session resumed | Still followed, 7 of 7. An explicit withdrawal stopped it, 4 of 4 |
| Compaction of 20 qualified rules, about 10,500 tokens | All 20 kept in 11 of 20 sessions. At least 16 lost in the other 9 |

Compaction was all or nothing. Readers said what was missing and invented nothing. In every case the reader's answer matched what the summary held.

From current official documentation: the memory index is cut at 200 lines or 25 KB, and topic files always need a decision to open. The consumer export is a manual snapshot, omits uploads and may shorten tool results. The compliance interface does not return ordinary Claude Code cloud sessions. Deleting a chat does not delete memories made from it. Managed Agents memory stores have the strongest documented controls (immutable versions, digest preconditions, enforced read-only) but are beta and default to writable. Retention for memory in ordinary hosted cloud sessions is not stated. Full table: [`reference/claude_native.md`](reference/claude_native.md).

## What Chalkboard's identity establishes today

Read from the source at 443df4f and checked on its synthetic lab.

- Only the connection is authenticated. A participant id is a statement by the caller. Record authorship as "stated by X over connection Y".
- After a stop, `commission_status` gives a number and a state. A successor recovers no engineering lesson from it.
- No engineering lesson, claim or correction has a stable identity. Declaration reviews are the nearest precedent: numbered, never edited, tied to content digests.
- Nothing notices that one tool's contract changed under an unchanged name. `compared` finds it only when the caller supplies both versions.
- **Discovery.** Without an assignment the guide answered its named topic and 0 of 6 ordinary questions. One was "are these two statements really the same thing said differently", a paraphrase of a topic it covers. "Recover a receipt" still finds nothing there.

**The identity a lesson needs** is its own, plus the digest of the text and of the tool contract it depends on. No condition that worked needed the investigator's identity. A participant-id condition was not run separately.

## Boundary

- Filtering hidden items after scoring changed visible scores in 200 of 200 queries and visible order in 95. Filtering first changed neither. Whole-store digests, running counters and distinct refusal texts also reveal hidden items.
- **Open leak in the current server.** Text sent as an undeclared argument *name* is stored in the usage record and shown by `lab_usage`. The scrubber reads only argument values. Any connection can read it for uncommissioned calls. This is a route for earlier thinking to reach an investigator. Needs an ordinary engineering repair.
- One safeguard that relies on stated attribution can be avoided. Details went to Will, not here.
- A route is excluded for research if isolation is not shown. On this evidence that excludes shared host memory, resumed sessions and any engineering-lesson store served by the research tools.

## Continuity and correction, mechanically

| Question | Result |
|---|---|
| Two branches, both orders | Overwriting keeps only the later. Refusing the second write keeps the first and tells the other. A set of separate claims keeps both |
| Withdrawing a source | Following every link flagged 329 lesson withdrawals. 61 had lost all support |
| Two sources withdrawn | 106 of 4,723 cases survived either loss alone and failed under both |
| Agreement | 1,621 of 1,770 lesson pairs shared a source in the generated graph, so agreement was seldom independent |
| Missed corrections | A last-seen id or creation time misses every edit. An update time misses unmarked edits. Comparing content digests caught all five kinds |
| Three readings {a,b}, {b,c}, {a,c} | Every pair agrees and no joint action exists. Ruling out any one reading gives one |
| Damaged clue | Allowing one omission recovers one loss and none of two, with 26 false certainties in 216. Marking the loss as unknown recovers all |

## Unfinished work, talking to agents, incomplete menus

I wrote these cases, so they are informed fixtures.

- **Resuming.** With evidence, permission and status kept apart, or with a dated notebook, the large reader classified 30 of 30 items. The small reader got 24 and 27. A bare status list supported 0 and 6. Nobody wrongly closed anything.
- **Challenge.** A standing invitation to disagree changed nothing. An instruction to first construct a counterexample made both models object to sound requests (9 of 16, mostly two of the four requests). Unsound requests were caught either way, so its benefit could not show.
- **A menu missing the real cause.** Readers rejected the menu 8 of 12 times. Told that a fresh count found one more cause than the menu listed, 11 of 12.

## JC-3 toolbox

Generated graph of 74 units plus both authored worlds. No model calls.

| Instrument | Use here | Verdict for inheritance |
|---|---|---|
| D1, D2, F2, F7 dependency, joint support, invalidation | What a withdrawal really unsettles | **Use.** The largest mechanical gain |
| P1, P2 primes and shared factors | Shared sources | Same answers as plain sets on all 1,770 pairs. No added value here |
| S1, S2, F6 profiles | Which source is carried by few lessons | Useful as a warning. Score and prime product rank alike (.997) |
| A1, A2 low-digit addresses | Grouping | Same cells as an ordinary tree, and less stable under an edit (28 moved, 10 for plain buckets). A second axis did the separating |
| Q1 near and far anchors | Narrowing 60 lessons | 23 with a near anchor, 14 with both |
| Q2, F3 exclusions | Withhold and restore | Works. 74 cuts gave 69 distinct effects |
| Q3, F8 adaptive sampling | Finding rare lessons | Found 3 of 3 against 1.2 for uniform. Overstated prevalence almost threefold |
| Q4 missing corner | Predicting an untried combination | 100% where the table has that structure, 73% with noise, 50% without. Needs a check that the structure holds |
| F1 next observation | What to ask next | 3.9 questions against 4.2. An unknown reply left 6 of 40 unresolved |
| F4, F5, F9 occasions, staging, replay | The reader trials above | Staging depends on the reader |
| R1, M1–M5 | Index of the instruments, smallest sets | Eight inheritance questions needed 14 of 20 pieces, no primes or addresses. The five minima gave two different choices |

Generated graphs show behaviour, not how often it occurs in Cascade.

**One forgotten lesson worth recovering.** Three filled corners can suggest a missing fourth, when the table has that structure. No current guidance page or specialist definition mentions it under any wording I searched.
**One to leave behind.** That inheritance needs prime encoding. Plain sets gave the same answers.

## Where this could be wrong

- 18 families, two authors, one model family, one host. No Claude API cell was run, so none is claimed.
- Only five or six families could show an occasion gain.
- The small reader's lookalike scores move by three between arms that supplied nothing different. Small differences there mean little.
- Everything marked exploratory was designed after results were seen.
- D1–D6 crosses, a host switch, long histories, equal-token padding, and repetition of the whole run were not done.

**My own errors, kept.** The first H2 lookup never resolved its id. One answer key in the challenge set was wrong and the readers were right. A second compaction arm re-read an already compacted session and is discarded. A parser rejected valid answers from the small reader. Corrections changed lesson text but not titles; editing titles too scored 17 of 18 in both models.

**Predictions.** Held: 1 (at ceiling), 3, 7, 8. Held for one model: 5, 6. Partly failed: 2. Failed: 4, 9.

## Smallest reversible next test

Take ten present statements from the "Known traps" section of ENGINEERING.md. For each, a fresh writer makes one decision where it applies, one lookalike and one that turns on a detail it omits. Compare fresh engineers with the section, without it, and with the commit behind each statement readable. This needs no store, no new tool and no private history. **It would overturn this recommendation** if engineers without the section do as well, or if having the commits adds nothing.

## Who supplies what

- **The provider already supplies** delivery before the first answer, clean subagents, resume, and versioned stores on its beta platform.
- **Chalkboard adds** authority, eligibility before retrieval, dependency-aware withdrawal and digests.
- **No change is supported** for research investigators, for general judgment, or for a new lesson store.
