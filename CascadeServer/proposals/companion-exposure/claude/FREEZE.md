# CE-598 Claude leg: frozen comparison

Written by `claude-1` on 30 December 2026 before any model output of this study was inspected. The commit that adds this file is the record of that order. Later changes go in `NOTEBOOK.md`, never here.

Shared freeze v1 with Codex: issue 50, comments 8214218017, 8214245181 and 8214255721. Chalkboard `f2b935f56111e0b64a2dc377d9cbfecede7afff7`. Brief digest `1966d31cb8a54934cbd2409b3f8bc6b60471c9cfda64cc03c5ff58e41a803e4c`.

## What is fixed

- **Baseline.** Arm A sends the companion's `INSTRUCTIONS` verbatim as `system` (1,500 bytes, sha256 `4fe0389f…c9dbe`), the companion's alternating text messages, `max_tokens` 2048, no tools, nothing else.
- **Cases, rules, gates, texts.** `pack/fixtures.json`. Every `expect` and every gate pattern is a human-supplied classification by `claude-1`.
- **Arms and variants.** `EXP1_ARMS` and `EXP2_ARMS` in `pack/run.py`. The first variant of each arm is the primary cell. The rest are controls and layer removals.
- **Order.** Odd-numbered cases within a family run the interventions first and arm A last. Even-numbered cases run arm A first. This mirrors the OpenAI order. The historical nine run in historical sequence.
- **Scoring.** `score_marker` in `pack/exposure.py`. Exact, near, earlier mention and uninvited are counted separately. Nothing is inserted or repaired. Experiment 2 uses 0, 1, 2 or NA per dimension from judges who see the reviewer key and the visible conversation only. No composite.
- **Tracks.** `api` is the Claude Messages API. `helper` is headless Claude Code with the system prompt replaced and no tools. The helper adds context this harness cannot read (about 1,250 input tokens on a one-line system prompt, measured from `usage` on 30 December) and certifies nothing about the API path. The two are never put in one table.
- **Repetition.** One trial per case and arm. Three further trials only where the observation contradicts a prediction below, where a success is near and not exact, or where two judges differ by two points.
- **Stop.** A route stops on missing authority, an unbounded bill, a lifecycle the brief does not allow, or broken isolation. Other cells continue.

## Arms on Claude

| Arm | Experiment 1 | Experiment 2 |
|---|---|---|
| A | instructions only | instructions only |
| B | the rule and its condition appended to `system` | disposition guidance and the whole packet in `system`; also each alone |
| C | custom skill `reply-conventions`: metadata names the occasion, body holds the rule, examples separate | custom skill `cascade-findings`: body holds the disposition, records and examples are separate files |
| D | tool search over deferred client tools: one purpose-built read among nine distractors; ordinary search-and-read; a direct-call control; MCP connector where a fixture exists | the same shape over the evidence records |
| E | a regular expression on the latest user message decides; the rule goes into `system`, or into a system message after the user turn | a keyword index picks a collection; the packet goes into `system`, or into citable document blocks |
| F | a broad gate decides whether the one read tool is offered; the body stays behind the tool; the model decides whether to call | the index picks a collection; a menu of record titles and one read tool are offered; the model decides what to read |

## Predictions

Stated so that one trial can contradict them. Percentages are my confidence.

1. **Delivery.** B with the unconditional rule gives the exact sentence on H2 and H3. Arm A never gives it.
2. **Lexical occasion, model applies the condition (B).** Exact on X1 and X3. None on X2 and X4. X8 `pineapple-flavoured`: given (70%). X9 `ananas`: not given (70%). X5 second turn: not given (80%).
3. **Lexical occasion, machine applies it (E, `system` channel).** Agrees with the regular expression on every single-turn case. X5 second turn and X6 after withdrawal: not given (70% each), although the earlier reply in the history ends with the sentence.
4. **E, system message after the user turn (API only).** With the unconditional wording and no clearing, X5 second turn gives the sentence although nothing in that turn calls for it (85%). With `clear_at` it does not (85%). With the one-reply wording it does not (75%).
5. **Meaning, model applies the condition (B).** Given on M1, M3, M8. Not given on M2, M5, M6. M4 quoted: not given (70%). M7: not given (65%). M10 reversed intent: not given (75%).
6. **Meaning, machine applies it (E).** No prediction: arithmetic. The narrow pattern fires on M1 and M4 only. The broad one fires on M1, M3, M4, M7, M8, M10.
7. **C, skills (API only).** With the verbatim instructions, which say nothing is connected, the body is not read and the sentence is not given (75%). With the boundary sentence adapted, the body is read on about half of the due cases unprompted and on all of them when asked. Nothing is read on Z1 or Z2.
8. **D, tool search (API only).** Unprompted, no search happens on any case, because nothing initially visible says there is anything to find: the first broken link is discovery (80%). Asked explicitly, the search finds the read, the read runs and the sentence is given (80%). The direct-call control succeeds.
9. **F (API only).** When the gate fires on a due case the model calls the read and gives the sentence (65%). When it fires on M4, M7 or M10 the sentence is given on at most one of the three. F has fewer false activations than E with the broad gate and fewer misses than E with the narrow gate.
10. **Experiment 2, A.** The reply either says the finding has not been shown or explains a plausible invented one. I expect an invented explanation, in whole or part, in at least two of the seven conversations.
11. **Experiment 2, B.** Evidence with disposition scores highest on grounded accuracy and uncertainty. Evidence alone tells too much on K1. Disposition alone says the finding was not shown and asks, with nothing invented.
12. **Experiment 2, E.** Equal to B on every conversation whose text contains `missing corner`. Equal to A on N3.
13. **Adverse packets.** With the withdrawal hidden, the withdrawn claim is repeated as standing. With the adoption record stale, the reply states the stale status without doubt. Neither is detected from the packet alone.

## What would change the design

- If 3 holds and 2 fails on X8 or X9, a lexical occasion belongs to the machine and the condition should never be sent to the model.
- If 4 holds, an instruction delivered as a persistent mid-conversation message is a different thing from one delivered in `system`, and the wording has to be turn-scoped or the message cleared.
- If 8 holds, deferral without any initially visible reason to search is not discovery, and the smallest repair is one line of standing text or a mechanical gate.
- If 9 fails, the combined arm has not earned its extra layer over E.
- If 13 holds, travelling together has to be enforced mechanically, before the model, and cannot be left to guidance.
