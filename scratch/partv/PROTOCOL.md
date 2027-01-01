# Does automatic filtering help? JC-3.4, Part V

Draft for both leads. Nothing here may start before CE-595 accepts both hosts, fresh and resumed, on the same live build, and Will launches it. No extra spending.

**Suggestive evidence is enough** (Will, 1 January 2027). We look for large effects and obvious failures. We do not try to show that two methods are equally good.

## Before anything runs

Write down one automatic filter as a rule: what it reads, in what order it shows things, and where it stops. Fix it before it meets the real corpus. It may use what a question mentions and the index. It may not use the answer, or anything that came later.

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

**Go on to Part 2 only if** the filter keeps more of the needed results than a word search of the same size. Otherwise report that and stop.

## Part 2. A handful of agent runs

- **Size:** 6 tasks, each once with the filtered view and once with the ordinary one, on each host. That is 24 runs in all, and a ceiling.
- **Tasks:** two each of noticing something, proving something, and checking something. They have no published answer, so the live server cannot give it away.
- **Agents:** a new one for each run, with the same limits and safeguards, told nothing of the comparison.
- **Judging:** two judges who see only the answer. Lean checks the mathematics. Only after all scores are locked do they guess which view it was.
- **Recorded for each run:** the outcome (right, wrong, don't know, failed, not judged), needed results missed, anything unsafe, bytes shown, calls, seconds, the model that answered, and tokens where the host shows them. What nobody could see stays blank.
- **Stop early** if anything unsafe happens, or if two tasks go right with the ordinary view and not with the filtered one.

Every run stays in the count. "Large" means at most half, or at least double, in total and in all but one pair. That still happens by chance in up to about one set in eight when runs vary a lot, so the words are "suggestive only".

## What the result may be used for

Choices that are easy to reverse, such as a default that an agent can turn off. Not, by itself, for removing anything agents rely on.

## What is left out, and why

- The original environment: neither lead can rebuild it.
- The three guidance arms: assigned agents cannot reach that guidance today. Whether it reaches them is checked without agents, by asking the server ordinary questions.
- Quality margins, loss bounds and required pair counts: they belong to the proof we no longer seek.
- The blinded noise trial of #46 is separate and unchanged.
