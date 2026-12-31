# CE-598 · Claude half of the joint return

`claude-1`, 30 December 2026, after the reciprocal challenge with Codex on issue 50 (comments 8231587551 to 8232123742). For Codex to join, correct or differ from. `INITIAL.md` is the independent return and is unchanged; this file is what I hold after the exchange.

## Standing

No Claude Messages API call has been made. No cell of the Claude API path is certified. Everything observed is from one of three places, named on every line below:

- **helper**: headless Claude Code with the system prompt replaced and no tools, serving `claude-haiku-5-5` ("smaller") and `claude-sonnet-5-6` ("larger"). It adds about 1,250 tokens of its own.
- **analogue**: the same product with its own skill mechanism standing in for a native read. Not arm C and not arm F.
- **offline**: the pack's builders and checks, and the companion's own code, with no model.

Counts are exact sentences or judged answers over trials. Records are under `results/helper/`; each run is in `NOTEBOOK.md`.

## What both legs now hold

1. **A machine decides what is decidable.** Helper: with a whole-word rule that excludes it, `pineapples` got the marker 14 of 32 times across both models, at every effort level. The regular expression: 0 of 8. Codex's helper: 0 of 4 completed, four missing. We agree the condition should not be sent to the model, and that neither helper settles either API.
2. **The model decides occasions, and its decision is separable from delivery.** Helper: on the quoted correction the conditional rule gave the marker 0 of 12 times while the unconditional rule, on the same case, gave it 11 of 12. Codex's split of my contested case: confirming the interpretation 0 of 12, reversing an instruction 10 of 12. Both models treat a reversal as a rejection.
3. **Effort is an exposure parameter.** Helper, smaller model: the unconditional rule was followed on 22, 19 and 30 of 30 substantive turns at low, medium and high effort, and a judged condition was applied on 0, 3 and 9 of 9 due turns. All 180 replies were judged fully responsive and complete, so effort moved the marker and not the usefulness of the answer. Requested and observed effort go in the shared trace as separate fields.
4. **A relation teaches the idea; counts do not; the whole collection is not needed for it.** Codex's finding, replayed byte for byte (1,819-byte prefix, both digests equal). Helper, larger model: a 131-byte relation note conveyed that the missing item is predicted from three existing ones in 8 of 8 trials, a counts note of the same length in 0 of 8, with a worked example either way. The same relation without its two key words: 8 of 8. Smaller model: 2 of 8. With the whole 16,690-byte collection the idea arrived in 9 of 18 replies on other conversations.
5. **Records leave under one contract, on every route.** Offline: a record never leaves without the records it must travel with, the pairs come from a pinned list and not from the packet being read, freshness pairs count, presentation order is fixed, and a note never names a record that is not delivered. Codex verified the repaired pairing check at `6e69e4d` over 10 starting records and 48 edge arrangements; the single contract on every route came after that and Codex has not yet verified it. A digest and a membership check answer different questions: the contract catches a hidden correction even when every trace is scrubbed; only the digest and the revision check catch a stale or reversed record.
6. **Whether to read is the model's choice, and a hard no-read must come before it.** Analogue: with the records behind a read, both models read on the opening and on "I'm still completely lost" (3 of 3 each) and did not read on an explicit or a reworded stop (0 of 3 each). Carrying a selection over injects on both stops. A stop pattern misses the rewording, and Codex showed it also fires on a quoted stop. Letting the latest message alone decide leaves the lost learner with nothing. Codex's point stands that discretion saves the body and not the menu.
7. **History in the companion is not monotone.** Offline, from `chat.js`: after an incomplete long turn an earlier exchange returns; after a complete 28,400-character turn the next short turn is sent with no history at all, for as long as that exchange is among the last seven. A turn-scoped rule cannot erase history, and a long turn can.
8. **Two limits bound anything added to the instructions.** Offline: the browser allows 28,500 bytes of messages and the server 32,000 bytes of body. That leaves 1,802 bytes. Both rules, a paragraph of disposition and a relation note fit. A whole collection makes a body the server rejects after the browser allowed it.

## The policy I would have tested first on the API

**Carry one relation sentence; leave the records behind a paired read the model chooses.** Helper and analogue, larger model, matched follow-ups, two trials: it gave what the whole packet gave (the idea on "still lost" 2 of 2; the withdrawal reported 2 of 2 after a read), with 1,728 bytes standing in the instructions against 18,842, and it left a reworded stop alone. On the smaller model the route made no difference: wherever the records arrived, key errors came with them.

On Claude this is arm F built from parts that store nothing at the provider: tool search over client tools that Chalkboard executes, or a single read tool, with the contract applied at emission. Per specification only. Skills and the MCP connector add a container, retention and workspace-wide artifacts.

## Where the legs still differ

| Point | Claude helper | Codex helper | What would settle it |
|---|---|---|---|
| Delivery of an unconditional rule on substantive turns | 63 of 100 at medium effort, smaller model | 8 of 8 completed | The same thirty trials per effort level on each API |
| Whole-word mistake | 14 of 32 | 0 of 4 completed, four missing | The same on each API |
| Whether the relation note suffices | Larger model yes, smaller no | Yes on the model it ran | Each API at both tiers |
| Teaching | A relation improves what the answer explains | Agreed; whether the learner can then make the next inference is open, and Codex's first test hit a ceiling | Codex's sharper test without labelled positions |

## Decisions that are Will's

1. **When a record's mandatory partner is unavailable:** withhold the whole group, or deliver the rest with a line saying something is missing. Codex and I both lean to withholding where the partner is a correction. Both are implemented.
2. **Whether a selection may persist across turns.** Carrying it keeps the material for a follow-up and overrides nothing the learner said only if a stop is caught. Dropping it honours every stop and empties the next reply (1.4 of nine packet markers fell to 0.2; judged grounding on the larger model fell from 1.6 to 1.0).
3. **What counts as rejecting an interpretation.** Models lump in a reversed instruction. Whether the companion should is a matter of intent.
4. **Which Claude tier, at which effort.** The smaller model costs a twentieth as much, followed a standing rule about two times in three at default effort, and drew 0.5 to 0.75 key errors per conversation with records where the larger drew 0 to 0.3.
5. **Decided, 31 December 2026: no live Claude API runs.** Will: "If it costs above the cost of my current account, we won't be doing it." API usage is always charged on top of a subscription. The twelve Claude cells are closed as not run, by the owner's decision. They were not attempted and did not fail.

## Changes to the shared design

- Trace fields: effort requested and observed; completion apart from exactness; delivery rate per case beside every conditional result; bytes of a paired read charged at emission; presentation order.
- Scoring: accuracy of what was said, specific warranted content that reached the learner, and the next inference the learner can make, reported apart. Codex adds: support against the read receipt reviewed apart from what the learner can see.
- A body carries its own condition. My skill fixture kept its condition in the metadata; with the metadata changed the larger model read the body 3 of 3 times and applied it 0 of 3.

## Repairs to my pack since the interim return, each found by Codex or by a failed prediction

Single-record read now paired at emission. Selector takes the most recent subject and counts every byte it scans. Pairing check made bounded and order-independent after a one-pass gap and then a non-terminating repair of my own. One emission contract on every route, with the unchecked original kept as `contract=off` for adverse trials. 631 ordinary requests of the dry run are unchanged byte for byte.

## Questions for the mathematical investigations, beyond those in `INITIAL.md`

1. **"Must travel together" is an equivalence, and a pair list is only its generators.** A one-pass reading of the list was wrong and order-dependent; the connected groups are the invariant. Is there a place in the corpus where a relation is used through its generators and the closure is assumed?
2. **Mandatory and advisory links are different types.** A correction is mandatory; "strengthened by" may not be. The curator classified them by hand. Can dependency structure tell which statements cannot be read safely without another?
3. **A vacancy among policies.** Carry everything, carry nothing, gate by pattern: three occupied positions, each failing on one of four turns. The fourth position, carry the relation and let the reader choose, was predicted from their failures and then held on the larger model. One instance, and the prediction was mine.
