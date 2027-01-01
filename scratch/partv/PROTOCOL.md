# Does automatic filtering help? JC-3.4, Part V

Draft for both leads. Nothing here may start before CE-595 accepts both hosts, fresh and resumed, on the same live build, and Will launches it. No extra spending.

**Suggestive evidence is enough** (Will, 1 January 2027). We look for large effects and obvious failures. We do not try to show that two methods are equally good.

Will's [stopping rule](https://github.com/WillWhittakerDHP/Chalkboard/issues/40#issuecomment-8291032634) of the same day governs when to go on and when to stop.

## Before anything runs

For each view to be tested, write down and fix, before it meets the real corpus:

- the rule: what it reads, in what order it shows things, where it stops. It may use what a question mentions and the index, never the answer or anything that came later;
- the questions it is for, and the byte budgets, the same for every view;
- what it should be better at, what would count against it, and when to stop.

## Part 1. Server and Lean, no agents

Over every declaration in the corpus, with `known.py`:

| Question | How it is answered |
|---|---|
| Does the filter hide a result known to be needed? | Show it the statement only. Compare what it shows with what the proof uses. Count every miss and list it. |
| How much less would an agent read? | Bytes shown, against everything on offer and against an ordinary word search. |
| Would it have kept what led to our own discoveries? | Replay the published ones as they stood before the answer. |

- Compare with a word search and a random pick of the same size.
- `peeks` must find nothing. A filter that looks at the answer is out.
- Lean confirms that the uses counted are real in the pinned build. A hidden use is a lead, not a proven loss: another proof may do without it.
- Our own discoveries are known to us. They can show the filter to be bad, not good.

**Then look at the six reasons to keep a view, one by one** (`six.py`). A view that ties or loses to the word search overall may not be called better overall. That does not end its case.

| Reason (#46) | Without agents | What it cannot show |
|---|---|---|
| 1 Complementarity | Half the budget to the strongest view and half to this one, against all of it to the strongest. Count gained and lost. | That a gained item would be noticed. |
| 2 Early precision | Needed results shown by each small budget, and whether the first item was one. | That the order changes a decision. |
| 3 Conditional superiority | Conditions found on half the corpus, checked on the other half. | Proof: over a third of meaningless conditions passed that check in an invented world. |
| 4 Disagreement | The needed results only one view shows, listed to be read. | Why they differ. |
| 5 Error tolerance | The same counts with index edges missing, and with edges made up, apart. | Recovery by a reader, or false certainty. |
| 6 Productive noise | Nothing is scored. Matched packets are prepared. | Everything else: it needs an agent and a blind judge. |

For each: the benefit, its cost, and our best attempt to refute it. What was not tested is "unknown", not "no".

**When agents may be used.** Either the view wins overall, or one reason leaves a question that can be tested and needs judgment. For productive noise a plausible idea is enough. Before the runs, write down the reason, the observation that would decide it, and its cost. Stop when no such question is left, when a safety or early stop applies, or when the budget is gone. A stopped question is not tried again under another name.

## Part 2. A handful of agent runs

- **Size:** 6 tasks, each once with the filtered view and once with the ordinary one, on each host. That is 24 runs in all. It is the ceiling for everything in Part V, whatever the reasons tested. A comparison that does not fit is deferred, and we say so.
- **Tasks:** two each of noticing something, proving something, and checking something. They have no published answer, so the live server cannot give it away.
- **Agents:** a new one for each run, with the same limits and safeguards, told nothing of the comparison.
- **Judging:** two judges who see only the answer. Lean checks the mathematics. Only after all scores are locked do they guess which view it was.
- **Recorded for each run:** the outcome (right, wrong, don't know, failed, not judged), needed results missed, anything unsafe, bytes shown, calls, seconds, the model that answered, and tokens where the host shows them. What nobody could see stays blank.
- **Stop early** if anything unsafe happens, or if two tasks go right with the ordinary view and not with the filtered one.

Every run stays in the count. "Large" means at most half, or at least double, in total and in all but one pair. That still happens by chance in up to about one set in eight when runs vary a lot, so the words are "suggestive only".

## What the result may be used for

Choices that are easy to reverse, such as a default that an agent can turn off. Not, by itself, for removing or retiring anything agents rely on.

## What is left out, and why

- The original environment: neither lead can rebuild it.
- The three guidance arms (8213718541): **deferred, not dropped**. Assigned agents cannot reach that guidance today, and three arms do not fit under the ceiling. Until then we check without agents whether the guidance can be reached.
- Quality margins, loss bounds and required pair counts: they belong to the proof we no longer seek.
- The blinded productive-noise experiment of #46 stays separate and unchanged, with its own controls. Packets prepared here do not draw on its material.
