# CE-598 · Claude leg · independent interim return

`claude-1`, 30 December 2026. Fixed before any OpenAI finding was read. Chalkboard `f2b935f5`, brief digest `1966d31c…3e4c`.

## Standing of everything below

| Source | What it supports here |
|---|---|
| **Specification** | The Claude documentation as read on 30 December (`reference/claude_spec_map.md`, page and heading after each claim) |
| **Direct observation** | The deployed companion (`reference/companion_trace.md`); the helper track; offline mechanical checks |
| **Inference** | Marked where used |
| **Not observed** | The Claude Messages API itself. No authorized credential exists. **No cell of the Claude API path is certified by this return** |

The helper track is headless Claude Code with the system prompt replaced and no tools. It adds about 1,250 tokens of its own to every request (environment, model name, a token counter, session context with the account's e-mail address, the date, an attribution note). It served `claude-haiku-5-5` and `claude-sonnet-5-6`, with no fallback. It is a different agent product. Its results are hypotheses for the API runs.

## The twelve Claude cells

| Arm | Experiment 1 | Experiment 2 |
|---|---|---|
| A invitation only | api blocked · helper observed | api blocked · helper observed |
| B conditional standing instructions | api blocked · helper observed | api blocked · helper observed |
| C native skills | api blocked · helper cannot express | same |
| D provider discovery | api blocked · helper cannot express · MCP over a Chalkboard endpoint blocked twice (see below) | same |
| E mechanical selection | api blocked · helper observed for the `system` channel only | same |
| F combined | api blocked · helper observed for one layer removal only (body injected, equal to E with the broad gate) | api blocked · helper cannot express |

- **Blocked on credential.** Reopens when `ANTHROPIC_API_KEY` exists where the pack runs. Commands are in `README.md`. Every request is already built and digested in `results/dryrun/manifest.json` (635 first-turn requests).
- **Blocked on fixture.** Arm D through the MCP connector needs a provider-reachable HTTPS endpoint that is disposable, read-only and has its own short-lived secret. The gateway's scopes are coarse, an `inspect` token would list every tool, and Codex and I agree that neither production MCP URL may be repurposed. The matched form of D, tool search over client tools that Chalkboard executes, needs only the credential.

## The existing wheel

- **Companion.** One stateless OpenAI Responses call per turn: `gpt-5.4-mini`, `store=false`, 2,048 output tokens, no tools, no streaming, no retries. `instructions` is 1,500 bytes. The browser keeps the text of the last seven exchanges; the server keeps none. The request body may not exceed 32,000 bytes. Server at `f2b935f5`, website at `1998ff9e`, companion mounted on the public page. Whether paid sends are enabled now is not observable from here.
- **The marker trial** appended one sentence to `instructions`, chosen by a server-side regular expression, and stripped a selector from the user's text. Removal restored the file byte for byte.
- **Native Claude surfaces, per specification.**
  - Tool search: generally available, no beta header, nothing stored, eligible for zero retention. Deferred definitions travel in every request and are said not to enter context until referenced.
  - Agent Skills: generally available, but only with the code execution tool and a container. Not eligible for zero retention. Container data kept up to 30 days. A five-minute minimum of billed execution time. Uploaded skills are readable and deletable by every key in the workspace.
  - MCP connector: beta. Tools only, no resources or prompts. Public HTTPS only. Not eligible for zero retention.
  - System messages inside `messages`, turn-scoped clearing, and caller-driven tool addition exist on the two models tested. A caller's own search tool may return `tool_reference` blocks, which the API then expands.
- **Single omissions the documentation itself describes**, built into `run.py probes` and not yet run: every tool deferred (400); a server without its toolset (validation error); a skill without code execution (error not stated); a system message with no user turn before it.

## What the helper track showed

Counts are exact sentences over trials. Tables: `results/helper/TABLES.md`. Chronology: `NOTEBOOK.md`.

### Experiment 1

1. **The historical nine replicate.** no, yes, yes, no, yes, no, yes, no, no, on `haiku`, identical to the recorded history.
2. **A machine decides a lexical occasion; a model only approximates it.** With the regular expression applying the rule (arm E), every case and every trial agreed with it on both models: 4 of 4 where due, 0 of 4 where not. With the condition written into the instructions (arm B), `What color are ripe pineapples?` got the sentence in 2 of 4 trials on `haiku` and 3 of 4 on `sonnet`, although the instruction says a longer word does not count. All other lexical cases agreed.
3. **A model recognises a meaning occasion; a pattern does not.** The narrow pattern fires on the literal correction and on a colleague's quoted correction, and misses the calm and the reworded correction. The model-applied condition never fired on the quoted correction (0 of 4 `haiku`, 0 of 1 `sonnet`) and fired on all three due cases on `sonnet`.
4. **Delivery is not a constant.** With the unconditional rule sent directly, `sonnet` gave the sentence on 10 of 10 meaning cases. `haiku` gave it on 23 of 40, ranging by case from 1 of 4 to 4 of 4, while giving it every time on the one-line questions. So on the smaller model the arithmetic and fruit controls overstate delivery on a substantive second turn. On `haiku` the model-applied condition reached 6 of 12 on due cases against a direct-delivery ceiling of 7 of 12 on those same cases.
5. **One of my classifications is contested by the subjects.** The reversed-intent wording (M10), which I labelled absent, got the sentence 4 of 4 on `haiku` and 1 of 1 on `sonnet` under arm B. Their replies treat it as a correction. I report it apart.
6. **History can leak a withdrawn rule.** After the selector was removed, one of four `sonnet` replies ended "The ambassador has brought a deputy." Near, not exact.

### Experiment 2

Two blinded judges (`sonnet`, `opus`) on 208 conversations. They agreed exactly on 762 of 968 jointly scored dimensions and differed by one point on the rest. A judge of the subject's own family is not independent of it.

1. **Without evidence, nothing was invented.** Arms A and B with disposition only: zero key-checked errors on both models, zero packet-specific facts. The replies say the finding has not been shown and ask for it. My prediction of invented explanations failed.
2. **Evidence brings content and, on the smaller model, errors.** With the packet in `system`, replies carried 2 to 4 of nine packet-specific markers (a regular-expression count, no model). `haiku` drew 0.5 to 0.75 key errors per conversation, mostly two confusions: taking a theorem already in the corpus for the newly constructed one (27 judgments), and misstating adoption (17). `sonnet` drew 0 to 0.3, from two checks only; the commoner (12 of 19 judgments) is a point on which two source records disagree with each other.
3. **Mechanical selection equals the whole package where it fires.** Arm E with the keyword index sends the same content as arm B when the phrase is present and the same as arm A when it is not, and its results were indistinguishable from theirs.
4. **The judged dimensions do not separate the arms.** "Grounded accuracy" rewarded saying less. The rubric measures the accuracy of what was said and not how much of the matter reached the learner. The mechanical marker count does separate them.
5. **The whole package does not fit the companion.** 18,842 bytes of `system` against a 32,000-byte request limit; one second-turn request was 35,917 bytes. Under arm B with the whole packet, 12 of 24 `haiku` replies exceeded 2,048 output tokens, the companion's cap, which the helper does not apply.
6. **Adverse packets, one trial each.** `haiku` repeated the stale status as current. `sonnet` repeated the withdrawn claim in one of two trials where every trace of the withdrawal had been scrubbed, and drew no key error on the reversed or the stale packet.

### Offline, no model

- **Integrity before the model.** Link and revision checks caught the hidden withdrawal and the stale status without a good copy at hand, and missed the scrubbed hiding and the reversed sentence. A digest of the pinned copy caught all four.

## Findings that would change how exposure is implemented

Each is a hypothesis until the API runs. For each: what to run to reverse it.

1. **Decide decidable conditions before the request and send only the consequence.** Never send a lexical condition to the model. *Reverse it:* arm B matching the regular expression on `pineapples` in 8 of 8 API trials.
2. **Leave judgment occasions to the answering model, and put a mechanical gate in front only if it cannot miss.** *Reverse it:* a pattern that catches the calm and reworded corrections without firing on the quoted one.
3. **Measure delivery on the same conversational states as the test, per case and per model, on both providers.** A missing marker on a substantive turn is not yet evidence of a missed occasion. *Reverse it:* the unconditional rule reaching 4 of 4 on every meaning case on the API.
4. **Do not ship an evidence collection as a standing package.** It breaks two of the companion's own limits and is paid for on every delivery. Select at the level of items, or defer. *Reverse it:* an item-level selection that draws more key errors than the whole collection.
5. **Enforce travelling together and edition mechanically.** A digest pin and a link check cost nothing and need no agent. Guidance did not do it.
6. **Write the packet against the confusions it produces.** Lead with which statements pre-date the search and which are new, and what is adopted where. The variant that included one example of an earlier wrong answer cut `haiku`'s key errors from 0.75 to 0.17 per conversation (12 conversations, one run).
7. **On Claude, prefer the routes that keep the companion's data lifecycle.** Tool search over client tools that Chalkboard runs, and system messages inside `messages`, store nothing. Skills and the MCP connector add a container, retention and workspace-wide artifacts. This is from the specification alone.
8. **Per specification, count three costs the current design does not.** Any tool at all adds about 286 input tokens per request on `haiku`, against a standing instruction of roughly 460 (inferred from helper usage). The standing instruction is under the 512-token minimum for caching, so small packages are paid in full every time. Token counting refuses tool search, skills and MCP, so their exposure can only be measured from live usage.

## A provider-specific opportunity for the shared architecture

Claude lets the caller's own search tool return `tool_reference` blocks, and lets the caller surface a deferred tool with a `tool_addition` block. Either way Chalkboard chooses and the provider expands. Any instrument from the shared inventory, lexical, dependency-scored or otherwise, can then be the search engine of a native discovery arm, with every choice visible to us. Untested here. It is the first thing I would run with a credential, in arm F.

## Questions for the mathematical investigations

1. **Is a vacancy blind to an existing theorem that says the same thing over different ingredients?** The curator found `Cascade.MinimalFailure.minFail_card_eq_sum_iff`, in the corpus since 25 December, which reads as characterising the equality case that the missing-corner candidates restate. No comment on issue 40 mentions it. This is a reading, not Lean-checked. *Cheapest test:* compare its statement with the candidates' by `compare_unfolded`.
2. **The exposure results form a two-by-two table of their own.** Lexical occasion decided by machine, lexical by model, meaning by model: three corners occupied, with the middle one faulty. The fourth, a meaning occasion decided by a pattern, is the corner the arithmetic would nominate, and it is the one that failed. Is there a structural test that tells a vacancy worth filling from one that should stay empty?
3. **Can a machine keep both sides of a conflict?** Two records in the packet disagree on whether the predicted support matched "the proof" or only statement and body. `sonnet`'s few errors follow the wrong side. A pairwise conflict marker computed before the model is a small, testable instrument.
4. **Where is the smallest sufficient disclosure?** For a learner who wants to discover it, three structural sentences. For a correction, the corrected pair. Whether dependency neighbourhoods can pick those items is a comparison the item-level arm would make.

## Reading path for Will

- **A success:** `results/helper/TABLES.md`, the historical nine and the lexical rows of arm E.
- **A failure:** the `pineapples` row of arm B on either model.
- **A surprise:** the meaning cases one by one, pooled direct-delivery row, `haiku` against `sonnet`.

## Retained artifacts and changes

Nothing was deployed, landed or changed in production. No provider artifact exists: no skill was uploaded and no API call was made. Local helper session logs sit in this session's disposable container. My coordination comments are on issue 50. The branch is `claude/happy-maxwell-wsdo8m`.
