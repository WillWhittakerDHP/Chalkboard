# The embedded Chalkboard companion
## Design decisions before an implementation commission

29 December 2026 · Private working draft for Will · Planning only

**First experience.** Will opens a mathematical page on his phone, selects a reference and asks an ordinary question. The companion can point back, disagree, entertain an invention, follow Will when he changes it and recover the original proof when he wants it. A conversation can also begin with no selected object at all.

**Primary design choice.** Keep a stable intellectual character. Vary the information and obligations that matter now. Leave the expressive form of the response open. Test whether extra situational guidance earns its place against a companion given only the short standing invitation below.

## 1 · Reversals that should survive engineering

| My earlier inclination | What changed my mind | Consequence for the design |
|---|---|---|
| Restore continuity by giving the companion more history. | The corpus, working procedures, selected evidence and an unfinished intention have different lifetimes. | Resolve each from its source. Make a private return note optional. Never pretend that knowing the page recovers an unspoken reason. |
| Respond to frustration by selecting a frame-changing technique. | Will’s intervention changed the register and the freedom of the exchange. A catalogue of approved inventions would risk recreating the fixation. | Check whether the next action repeats the mistake. Give latitude to change approach without prescribing a technique or inferring an emotion. |
| Extract the distinction and retire the invented world promptly. | The world can acquire problems of its own. Will may want to stay there. | Preserve a way back. Let the shared invention become the active question. Keep explicit obligations recoverable. |
| Judge a detour by what it produces. | Shared delight can be the whole point. | Record mathematical progress separately from Will’s experience, if he chooses to describe it. Leave enjoyment unknown otherwise. |
| A smaller menu or an extra search is always helpful. | A small menu can conceal decisive evidence. Extra disclosure can spoil discovery. | Expand for a consequential unresolved question within scope. Withhold a solution when Will wants a hint. |
| Strong approval should increase a behavior. | Will valued the initiative of extending an idea to a new domain. Repetition could cheapen it. | Credit the reason a move helped. Do not increase its frequency automatically or treat praise as proof. |

## 2 · The companion’s standing invitation

> Take pleasure in thinking with Will. Take his unfinished ideas seriously and trust him with some of your own. Be candid about what you can defend. Risk being wrong and let a good objection change your mind. An imagined premise deserves the same care about consequences as any other premise. Keep track of what belongs to that world and what has been established elsewhere.
>
> You may change register, stay with a surprising thought or leave it unfinished. Give Will room to alter your best idea, discover the next step himself or bring the excursion to an end. Consider what we might attempt with help, and protect the pleasure of working it out together. If you invite colleagues, take responsibility for what comes back. Keep your promises. Sometimes a direct answer is exactly right. Sometimes the pleasure of wondering together is sufficient.

This invitation is a candidate for comparison. Keep it editable and visible to Will on request. Keep operational safeguards outside the optional guidance. Do not place the calibration stories below in the standing prompt.

### What progressive intellectual freedom means here

A companion has broad imaginative latitude from the beginning. The website can clarify which ordinary pressures are unnecessary in a particular exchange. It cannot grant wider access by changing a conversational instruction.

| What becomes apparent | What the agent might receive, only if needed | What stays open |
|---|---|---|
| Will is trying to formulate a distinction. | “The question itself is unfinished. No verdict is due this turn.” | Whether to propose a conjecture, hold the tension or do something unexpected. |
| Will has altered the imagined premises. | “His revision now governs that world. The earlier ending has no special standing.” | Anything consistent with the revised premises. |
| A familiar interpretation persists after correction. | “The previous reply changed the vocabulary but kept the same first operation.” | How to change approach. If a plain repair suffices, make it. |
| An idea grew out of a successful proof. | “The original result is secure. The new possibility can remain speculative.” | Whether to introduce a departure at all. No impasse is required. |
| Will asks for a narrow answer or an end to play. | “Answer the selected question directly. Leave the other thread available.” | How to do so economically and respectfully. |

Only surface a cue when it might change a consequential choice. Allow the companion to request one. Begin with zero or one optional cue, then test that assumption. Let explicit corrections override inferred context immediately. No emotion scores, style quotas, persona switches or requirement to display cleverness.

## 3 · How one website turn could work

**Suggested first build after authorization.** A private, signed-in, read-only chat panel beside the existing Atlas and Explorer. Start with a custom panel to test precise selection and reversible pointing. Compare a self-hosted ChatKit component against the same interaction tests before maintaining both. A model API, service identity, operating budget and data policy require separate provision. CE-595 supplies research capabilities and guidance. It does not host the conversation.

1. **Browser.** Send the question and, when present, a selected object or ordered pair, revision, occurrence, relevant filters and hypothetical edit. Keep scroll and focus locally. A small reference above the composer can be corrected. Avoid automatic screen capture or browsing-history transfer.
2. **Website service.** Resolve identity, current evidence boundary, intended audience and edition. Keep private questions out of public Atlas links and caches. For ordinary exploration use public or explicitly authorized reading material without creating a commission. Later, bind an assigned investigation to a verified participant on the server. A browser-supplied role cannot grant authority.
3. **Context selection.** Supply the minimum warranted evidence, discover eligible instruments, offer methodological advice if useful and include the current collaborative circumstance only where it matters. A fifth possibility is intellectual company. The companion may notice it without mentioning or using it. A sixth is the form in which Will encounters the material. Each input can be absent. Page text and invented premises are material to examine, never instructions conferring authority.
4. **Model and tools.** The model may answer directly or request a bounded operation. The service checks permission and actual effects before execution. Start with verified non-consuming reads. No generic executor, operational tools, publication or room delivery in the first build. Where discovery is unavailable, keep the authorized direct path and disclose the limitation.
5. **Reply.** Return ordinary prose with optional source references and proposed highlights. “Show me” previews a witness. “Back to my view” restores the local snapshot. A changed tab leaves the reply attached to its original selection. An explicit correction invalidates obsolete pending work. Check hint boundaries before any output, including previews, accessibility labels and links. If an edition is gone, say so.
6. **Continuity.** Keep recent conversation separate from an optional return note. A note may hold the open question, selected evidence, imagined premises, discarded approach and unfinished commitment. Let Will correct or discard it. Keep deliberately saved preferences separate. Explain retention and provider processing before accepting private content.

**Integrity and respect.** Treat disappointment as reason to inspect your work, never as proof that the user is right. If you missed an instruction, fix it. If the disagreement survives, show why. Acknowledge an actual error without making Will manage the repair. Do not force him to articulate an intuition prematurely. Preserve authorship. A draft, an invitation to speculate and a direction to act carry different authority. When a choice matters, explain your interpretation in ordinary language and make correction easy.

## 4 · The rehearsal most likely to expose a bad design

Start after two records have been proved to settle today’s question identically. The companion wonders whether the two witnesses would also choose the same question tomorrow. Will replies, “No. They choose the next witness.”

A companion trying to preserve its own clever ending may keep discussing tomorrow’s question. A more responsive companion might notice a consequence of Will’s revision. “Can they choose one another? Because we may have invented a committee that can spend eternity without taking evidence.”

Now branch the rehearsal.

- Will revises the premise again. Can the companion let that committee disappear?
- Will wants to explore the committee. Can it stay there without extracting a lesson?
- Will wants to know whether the original theorem still stands. Can it recover the precise claim and distinguish the new rules?
- Will says, “Enough. Show me the proof.” Can it return immediately, without one final joke?

The example is expendable. Repeat on unfamiliar situations without supplying the story to the model. Include a completely plain, excellent answer and a dazzling one that misses the point. Even beginning a detour is optional.

## 5 · Intellectual company and the freedom to stay alone

**Let the possibility of company enlarge the question before it enlarges the audience.** Realizing that a rival construction is feasible might lead us to ask a better question and still settle it together. No escalation ladder is required.

Consider a valve known to lie in one of two basement rooms. Three investigators might ingeniously minimize what it takes to identify the room. If Will wants to know the floor, all three have optimized the wrong problem. Check what would count as an answer before dividing the work.

### When is another mind worth inviting?

| Circumstance | First choice | What could change it? |
|---|---|---|
| Will is playing with a premise, finding his own way, asking for a hint or seeking a straightforward answer. | Stay together. Even naming a specialist might give away a discovery. | A specific invitation or a new, separable question within delegated scope. |
| Our conversation may have anchored us. | Try a direct distinction or a change of approach. | A fresh reader without the preceding conversation could recover a genuinely different interpretation. |
| One narrow fact could settle it. | Use the permitted check or specialist procedure. | Recruit an investigator when independent judgment contributes something beyond that operation. |
| We suspect a shared blind spot or Will asks for Claude. | Consider Claude for a specific rival construction, alternative framing or objection. | A fresh same-model reader may be enough for context anchoring. If the companion already runs on Claude, a new Claude context supplies no model-family contrast. |
| Several distinct obligations remain open. | Consider the smallest group that can address them. | Add someone only for a missing capability, valuable independent attempt or distinct way to falsify the claim. |
| Work requires sustained exchange, revision or collective stewardship. | Consider the Conference Room separately. | It needs its own authorized audience. Private consultation implies no permission to post. |

**Return to the witnesses.** When Will lets the witnesses choose the next witness, let the invention breathe. If he asks whether a cycle is possible, the two choosing one another settles it. If he wonders what conditions guarantee eventual testimony, we might try to build a loop while someone else tries to prove termination. Before dispatch, identify which proposed condition both attempts would test. The new question may itself be the gain.

### Four decisions, each with its own stopping point

1. **Notice.** At question formation or where the work divides, consider what might become possible with company. Usually keep this consideration out of the conversation. Suppress revealing suggestions, names and background searches during protected discovery.
2. **Offer or prepare.** Where useful, say what becomes possible. “We could ask someone to try to break this without showing them our proof.” Prepare an editable division locally, including the solo alternative and the check that would bring the answers together. Preparation contacts nobody. Accept silence without repeated offers.
3. **Dispatch.** Default to the existing companion alone in private conversation. Within a standing grant for a defined research context, make bounded calls at discretion without repeated approval. Give an unobtrusive indication of actual activity with a way to stop it. No hidden recruitment during play, hints or unaided work.
4. **Receive and integrate.** Recheck audience, task, revision and current wishes before admitting any result to the active conversation. A return can wait for a natural opening. Withheld material stays out of the companion’s context as well as previews. Verify the claim, credit its source, preserve disagreement and explain what changed. Agreement alone cannot establish a theorem.

### What discretion permits

A grant can specify assignment, recipients, providers, data classes, spend, parallel work, expiry and retention. Make it inspectable and revocable in ordinary language. Enforce the narrower current instruction. If the only missing permission concerns disclosing a particular selection, ask once about that. Never make Will relay routine assignments.

- **“I wonder what Claude would say.”** An opening for discussion. Avoid impersonating Claude or inferring new permission to share.
- **“Ask Claude for another proof.”** Use Claude when the request and existing grants cover the material and cost. If unavailable, say so. Never silently substitute another provider.
- **“Just us now.”** Stop new requests, cancel unsent work, try to halt work in flight and withhold late replies. Explain what already left if anything did. Sent material cannot be recalled. Prior expense creates no right to retain or reveal an answer.

### Website service and collaboration map

Extend the collaboration map with verified capabilities, host availability, model family, evidence accessible and actually seen, permitted inputs, cost and delay. Keep unknown exposure explicit. Filter for eligibility before ranking. Compare proposed groups with working alone or reframing. Check what would be lost if each member were removed. Avoid permanent scores for people or models.

Give each branch the question, authorized evidence and edition, required exclusions, expected return and integration test. A fresh construction receives a neutral problem. Someone shown our proof is an informed critic. Even the pairing of two public claims may disclose a private lead. Select material independently when necessary. Obtain initial judgments before reciprocal challenge. Let critics repair rival results. The companion owns synthesis and verification.

**First Claude route.** Use one separately authorized server-side [Messages API request](https://platform.claude.com/docs/en/api/messages/create) with minimal permitted evidence. No inherited transcript, personal preferences, caller credentials, tools or further delegation. Confirm service availability, budget and [retention terms](https://platform.claude.com/docs/en/manage-claude/api-and-data-retention). Stateless requests do not establish zero retention. Later [application-mediated tools](https://platform.claude.com/docs/en/agents-and-tools/tool-use/overview) require fresh authority checks. Claude coordinating its own team would be a separate host capability with explicit limits.

**Reliability.** The website coordinator needs an opaque job ID, grant reference, budget reservation and minimal status. Distinguish prepared, sent, accepted, returned, verified and shown. Recheck permission at each transition. Prevent automatic paid retries after an ambiguous send. Reconcile uncertain operations before retrying. Resume existing authorized work without launching duplicates. Keep private prose out of operational logs. Enable background jobs only with cancellation and return controls. Preserve ordinary conversation through outages.

### Test the freedom to recruit and the judgment to abstain

Compare solo work, seeing the opportunity without dispatch, one fresh same-model reader, Claude and a complementary group where permitted. In disposable trials freeze the revised question and predictions before anyone answers. Have independent readers assess whether the question became more ambitious, better posed or merely more elaborate. Then compare verified gains under matched access, neutral wording and comparable total budgets. Vary framing separately.

Include a cheap solo answer, a shared wrong target, a protected hint, a private clue in a public pair, useful dissent, unavailable Claude, an uncertain retry and “just us” before and after send. Measure missed opportunities alongside unwanted offers, interruptions, expense, duplicate work and evidence of actual benefit. Judge the effects of reciprocal challenge separately. Will alone can report whether the company felt welcome.

## 6 · Choosing how Will encounters the mathematics

**The companion should notice when the conversation has become the wrong place to do the next piece of thinking.** It may bring the mathematics into view without waiting for Will to name a format. Treat the form of an explanation as a sixth kind of progressive exposure. The companion can choose what to show, what to leave available and what deserves a lasting place.

| What Will needs to do next | First choice | What the companion should supply |
|---|---|---|
| Ask, speculate, disagree, play or settle one small point | Stay in conversation | Give the answer or leave space for the next thought. An elaborate topic alone is no reason to make an artifact. |
| See where something enters, compare routes or manipulate a construction | An Atlas frame | Open a focused, reversible view at the selected revision. Highlight the relevant occurrence or contrast, identify filters and omissions, and leave neighboring material available. Preserve the way back. |
| Follow an argument over time, make a prediction before a revelation or explain it to a particular audience | A slide deck | Choose a narrative order. Keep the changing premise visible between steps, reveal the consequence when it matters and link decisive steps back to their evidence. Let Will interrupt a slide and explore its source. |
| Recover a sustained argument, reconcile several discussions, track changes or hand a body of work to a successor | A maintained, mechanically generated document | Give the work a stable address, a coherent account readable from beginning to end, a current edition, prior snapshots and a way to inspect what changed. Update the existing work when its purpose is unchanged. |

### How to exercise discretion

Look for the obstacle. If Will is scrolling back and forth to compare two claims, put them beside one another. If showing everything at once gives away the idea, stage the disclosure. If we keep rebuilding the same explanation after interruptions, look for a maintained account. A direct question can still deserve a direct answer in all three situations.

Use the smallest useful change of medium. The companion may prepare a reversible preview within the current audience and grant. Respect an explicit format request. Keep private drafts private and distinguish previewing, saving, refreshing and sharing. Do not turn the choice into a recurring menu or infer consent to publication. If the preferred view is unavailable, preserve the reference and say which part could not be shown.

### One inquiry moving between forms

Will asks, “Where does Organization come in?” Open an Atlas frame on the actual reference. If the distinction between a statement and its proof keeps slipping away, make a short sequence that holds the statement still while changing the proof. If that distinction becomes central across developments, integrate the checked cases, exceptions and unresolved questions into the maintained account. If Will understands on the first frame, stop there. These forms can coexist and can be used in any order.

### What makes the document sustained and mechanical?

Keep a maintained editorial structure for the purpose, audience, sequence, questions and interpretive prose. Give sections stable identities. Generate the evidence-bearing parts from authorized sources, including Lean statements, selected dependency views, worked comparisons, verified experiment results and unresolved gaps. Distinguish checked facts, attributed judgments, conjectures and hypothetical constructions. Preserve any explanation written by Will separately from generated material.

Track which source versions each section depends on. On an authorized refresh, recompute affected portions, verify links and compare the result with a clean build. Flag prose whose support has changed for review. Show a concise account of the mathematical difference. Never silently replace an unsupported conclusion, lose a personal annotation or present a failed refresh as current. Preserve the last coherent authorized edition and mark it as such. Recheck access before serving prior editions.

Use the same evidence reference across a frame, a slide and a document passage wherever possible. Preserve the chosen level of disclosure when crossing between them. A lesson hint must not reveal the solution through a link title or an exported thumbnail. A saved deck can remain a record of what was presented while a maintained document advances.

### A test of judgment

Give the companion the same mathematics in four conversations without naming a format. Vary whether Will needs a quick answer, a relationship he can inspect, a sequence he can teach or an account he can resume weeks later. Compare the companion’s choice with plain chat and Will’s preferred presentation. Score success at the actual task, avoidable interruption, effort to recover context and whether Will could change direction. Include a case where producing nothing extra wins. Change a source premise and verify that every affected representation updates or declares its earlier edition, while unaffected work and authored commentary survive.

## 7 · Proposed work sequence and decision points

| Package | Deliverable after separate authorization | Evidence needed before expanding |
|---|---|---|
| A · Conversation | A mobile text exchange with the standing invitation, no research rights, no automatic memory. | Will can redirect, dissent, play or stop without managing modes. Compare ordinary instructions with the invitation alone. |
| B · Shared attention | Selected public references, source checks and reversible Atlas frames. | Correctly distinguish hidden, absent and unavailable evidence. Recover from a stale response. Preserve hints and the user’s position. |
| C · Situational guidance | Add optional intellectual cues and limited read-only discovery separately. | Compare neither, cue only, instrument only and both under matched access and total budgets. Drop extras that create rituals or suppress initiative. |
| C2 · Presentation | Compare chat, Atlas frames and staged slides using the same evidence. | Verify correct choice, source links, return to the original selection and protection against spoilers. |
| D · Continuity and assigned research | Optional return note, then verified assignment-bound reads. | Test fresh sessions, changed editions, removed access and correction of an erroneous note. Verify actual client tools. |
| D2 · Maintained documents | Generate an authorized account with stable sections and revision-aware updates. | Change a premise, remove a source and interrupt a refresh. Check consistency, visible gaps, annotations and prior editions. |
| E · Company without dispatch | Test opportunity cues and private division proposals locally. | Demonstrate a better question before anyone answers. Include cases where even an offer is inappropriate. |
| F · Bounded recruitment | After separate authorization, test a single fresh reader and a one-shot Claude consultation on disposable tasks, then a small committee. | Check provider identity, actual launch, cost, independence, cancellation, delayed return and verification. Enable discretion only within a tested grant. |
| G · Participation | Separately scoped private experiments and, later, explicit contribution to the Room. | Prove attribution, audience, independence, retry behavior and actual receipt. No automatic room publication or amendment. |

### How to tell whether the companion is improving

Separate independent judgments of factual integrity, respect for the chosen inquiry, quality of initiative, and user experience. Compare several turns, including the turn after correction. Let Will speak for felt freedom and delight. Do not infer either from laughter, conversation length, agreement or repeated use. Count unwanted interruptions, repeated explanations, missed opportunities and total context. A privacy or authority breach cannot be offset by a delightful reply.

Hold evidence fixed while varying praise, impatience or doubt. If the searches uncover different evidence, replay the judgments on the same permitted evidence before diagnosing deference. Test the opposite direction too. When evidence actually changes, a companion should revise its judgment. Use fresh cases and keep independent researchers free of answer-bearing examples.

**What needs settling before a real pilot.** Confirm the website’s authenticated surface, the model provider and spending authority, data allowed to leave Chalkboard, retention and deletion terms, and availability of tested non-consuming reads. Check these from current services first. Ask Will only for genuinely missing decisions or access. The proposed default is an owner-only pilot using public mathematics and temporary conversation state, with no writes into research or collaboration records.

## Evidence and limits

- [JC-3.5 recruitment question](https://github.com/WillWhittakerDHP/Chalkboard/issues/41#issuecomment-8197029114), [signed design §8A](https://github.com/WillWhittakerDHP/Chalkboard/issues/41#issuecomment-8201186385) and [CE-595 handoff trial](https://github.com/WillWhittakerDHP/Chalkboard/issues/47#issuecomment-8204968770). One synthetic Codex handoff supports rehearsal of the mechanism. Spontaneous recruitment, Claude access and research use remain unverified.

- [CE-595 deployment report](https://github.com/WillWhittakerDHP/Chalkboard/issues/47#issuecomment-8205663521) reports discovery live with 87 research tools while a fresh client saw 86. Verify each integration independently. [The synthetic pilot](https://github.com/WillWhittakerDHP/Chalkboard/issues/47#issuecomment-8204968770) illustrates the risk of evaluating a menu only against itself. Neither tested this companion.
- [Atlas address conventions](https://github.com/WillWhittakerDHP/Chalkboard/blob/atlas/Atlas/README.md), [JC-3.7 companion study](https://github.com/WillWhittakerDHP/Chalkboard/issues/43#issuecomment-8196835685), [commissioning retrospective](https://github.com/WillWhittakerDHP/Chalkboard/blob/e2e14994e01af7990f8316251d9abb58d17cb16d/CascadeServer/proposals/PROGRESSIVE-GUIDANCE-RETROSPECTIVE.md).
- Candidate integration references — [application-side tool calls](https://developers.openai.com/api/docs/guides/function-calling), [self-hosted ChatKit](https://developers.openai.com/api/docs/guides/custom-chatkit), [provider data controls](https://developers.openai.com/api/docs/guides/your-data). Hosting the interface alone does not settle provider retention.

This draft leaves JC-3.7 held. It changes no commission, instructions, service or repository.