# Cascade · The companion on the front page
## Design-agent brief for the implementation plan

**Prepared for Will · 29 December 2026 · Design only**

### Assignment

Prepare the executable engineering plan for a mathematical companion at [cascadelab.dev/](https://cascadelab.dev/). Will should be able to arrive with an unfinished thought and start typing **on the landing page itself**. A worthwhile conversation is the first deliverable. Qualify the available Chalkboard reads and design the complete family of future operations alongside it. The first conversation must work before any generator, research job or outside colleague is available.

You may convene fresh committees at your discretion for implementation advice. Useful divisions include mobile interaction and accessibility, mathematical operations and common contracts, model hosting and access, temperament and evaluation, and an independent challenge to scope. Choose a narrower division or work alone if it serves the question. Give reviewers distinct problems, obtain independent answers before reciprocal challenge, and own the synthesis. Ask what could be removed and which intellectually important possibility each simplification would lose. Give an objector room to improve the proposal.

Return **one implementation plan ready for a subsequent engineering commission** and the reconciled JC-3.7 handoff. Resolve ordinary design choices yourself. Identify only genuine owner decisions, unavailable services, costs and grants. This brief does not issue a CE, launch JC-3.7, authorize paid consultations, change permissions, amend GitHub, implement software, deploy, or run GitHub Actions.

## 1 · The nonnegotiable first interaction

The source in [Lessons/home.html](https://github.com/WillWhittakerDHP/Chalkboard/blob/main/Lessons/home.html) has a Cascade masthead, a version line and a directory grid. **Insert a small inline composer immediately after the version line and before that grid.** Keep the existing page, heading, typography, colors, version and public links.

- **Signed in.** A real, visible text field with “What are you wondering about?” and a send control. One tap in the field starts writing. No preliminary click, widget launcher, separate chat page, mode picker, project selection or greeting occupying the screen.
- **Signed out.** Put a compact “Sign in to talk” entry in that position. After sign-in return to the same field. Keep private drafts out of the public page. Owner-only is the recommended initial audience.
- **After sending.** Expand the conversation in place. Keep the page address. On a phone let it fill the usable viewport with the composer above the keyboard. Preserve scroll while rereading. Collapse returns to the directory with the in-memory exchange and draft intact. Distinguish collapse from ending a session. Show when leaving would discard the only copy.
- **Inside the exchange.** Support readable math, selection, quoting an earlier phrase, Stop, Copy and a fresh conversation. Pasting is sufficient initially. Handle keyboard-only operation, enlarged text, assistive reading and a long expression without horizontal page overflow.
- **If chat fails.** Preserve the directory, public lesson access, version fallback and Scheduler isolation. No model call or private conversation fetch just because the page loaded. Preserve a valid session’s draft. Never repeat an uncertain paid send silently.

Return annotated phone and desktop views for signed out, ready, active, interrupted and collapsed states. Verify the current deployed layout before fixing dimensions. The placement above is a decision, not a question for another design round.

## 2 · Preserve the intellectual relationship

The six dimensions are knowledge, instruments, intellectual guidance, freedom and collaborative circumstances, intellectual company, and expression. They are resources for the companion’s judgment. Keep them out of the way of the person typing.

**Candidate standing invitation.** Compare this with a shorter version on unfamiliar conversations. Keep one authoritative source. The tests and examples below do not belong in every model prompt.

> Take pleasure in thinking with Will. Take his unfinished ideas seriously and trust him with some of your own. Be candid about what you can defend. Risk being wrong and let a good objection change your mind. An imagined premise deserves the same care about consequences as any other premise. Keep track of what belongs to that world and what has been established elsewhere.
>
> You may change register, stay with a surprising thought or leave it unfinished. Give Will room to alter your best idea, discover the next step himself or bring the excursion to an end. Keep your promises. Sometimes a direct answer is exactly right. Sometimes the pleasure of wondering together is sufficient.
>
> When a correction changes the goal, change the work. Recognize when another mind or another form of expression could help. Use only the means actually available. Be clear about what you inferred, what you verified and what you did.

**What the design must remember.** Earlier proposals overprescribed creativity, hurried back from imagined worlds, and treated delight as useful only if it produced mathematics. Protect the freedom to initiate a departure during a successful investigation, take a changed premise seriously even if it ruins a clever ending, linger when Will joins in and stop when he asks. Preserve a way back without forcing a return.

When frustration appears, inspect the next intended action. Fix a missed instruction directly. If the response keeps repeating a mistaken operation, make room for another approach. No prescribed analogy or inferred mood score. Preserve sound dissent. Strong approval can identify a valuable contribution without making it true or demanding its repetition.

Test standing guidance alone against occasional relevant cues. A cue may release a pressure such as “No verdict is due this turn.” Let silence be a successful outcome. Keep safeguards unconditional. Evaluate behavior over several turns, separately from wit, agreement, time spent and output volume. Will’s experience of delight or respect is his to report.

## 3 · Symmetric operations

**Account for every cell.** In the implementation design, give each a stable reference and a disposition. Reuse real behavior where verified. Specify an honest stub for every unimplemented operation. Keep unusual combinations available for examination even when the design team doubts their usefulness. Consolidate shared work behind the interfaces. Thirty-six cells need not become thirty-six tools.

| Operation | Atlas | Book | Slides | Mathematics |
|---|---|---|---|---|
| Discover | Find a region | Locate a passage | Find a lesson step | Locate a declaration |
| Compute | Derive a layout or relationship | Calculate prerequisites | Determine a reveal order | Calculate a result |
| Show | Focus a frame | Present a passage | Reveal a step | Display a statement or proof |
| Compose | Assemble a map | Develop a monograph | Build an argument in stages | Construct an object or argument |
| Compare | Contrast regions | Compare treatments | Contrast explanations | Distinguish developments |
| Manipulate | Change filters | Reorganize sections | Alter progression | Vary assumptions |
| Verify | Check reference coverage | Check claims and references | Check examples and reveals | Check a proof |
| Revise | Update a view | Prepare another edition | Amend a lesson | Revise a declaration |
| Explain | Account for a relationship | Develop an argument | Explain a transition | Reconstruct a derivation |

**Account also for all ten proposed capabilities.** Compute and compare are shared rows. Experiment varies a premise in a controlled fork. Simulate follows a system through successive states. Illustrate creates a visual representation. Demonstrate walks through an operation. Teach adapts to the learner. Consult seeks another perspective. Recruit forms and coordinates a team. Resume recovers an intellectual thread. Map each to a shared operation, a composition or its own stub and explain why. Preserve a way to distinguish their outcomes during evaluation.

**Test consolidation against counterexamples.** Computing a result, showing an existing result and composing a new argument have different evidence requirements. Rearranging a lesson privately and revising the corpus have different authority. A draft for a colleague is not a dispatch. Try the same selected object across media and the same operation across audiences before merging implementations.

### What a stub means

Give each capability an intended result, eligible situation, reason to withhold it, minimum inputs, source and edition, audience, effects, required permissions, useful fallback, evidence of success and a test for replacing the stub. Record maturity separately from present availability and actual outcome. A working renderer may be barred in a hint. An unavailable renderer can coexist with a successful in-chat explanation.

Keep stubs **discoverable as possibilities** in an owner-only inspector and eligible design trials. Never advertise nonexistent execution to a model as a functioning tool. A real preparation function may return a draft or plan, named as such. Withhold even the name or preview where it could leak a protected clue. The inspector should explain the gap without copying transcripts or becoming a required step.

| Desired result | Useful first response | Evidence still owed |
|---|---|---|
| Atlas frame | Verified revision-specific link or a precise quoted reference | A frame actually opened on the right target |
| Maintained book | Sustained, copyable in-chat reading | Stable address, verified sources and successful refresh |
| Slides | Staged explanation with room for prediction | A rendered sequence or exported deck |
| Computation | A defensible derivation, a bounded verified read, or a proposed check | Actual execution and its stated scope for any claim of a run |
| Claude or committee | An independent question prepared privately | Authorized dispatch, identifiable return and verification |
| Resume later | A copyable return note | Authorized persistence and a fresh-session recovery |

## 4 · Engineering choices to settle

1. **Hosting and privacy.** Compare an isolated, separately authenticated component embedded in the page with an equivalent site-owned panel. Recommend one after checking mobile sign-in, origin isolation, streaming, safe rendering, accessibility and recovery. Existing lesson invitations identify feedback authors only. Preserve public navigation and framing protections. Keep model credentials server-side. Verify the permitted model service, spend, retention and audience before a pilot. No automatic transcript archive, personal profile, Scheduler data or Ops credential.
2. **Progressive discovery.** Start from the question, then check the website’s own identity, grant, deployed route, client schema, audience, edition and exercise restrictions before ranking. Use an eligible direct call when appropriate. Compare a small initial offer with alternatives discoverable on demand. A partial menu cannot prove absence. A hint must remain a hint even in accessibility text, link titles, previews and late replies.
3. **Chalkboard integration.** Qualify the exact arguments, response fields and effects of seven initial candidates — `get_active_foundation`, `landscape`, `development`, `search_theorems`, `search`, `fetch` and `existing`. Use compact or budgeted reads, current name or word searches, bound declaration IDs and name-only consolidation. Check middleware for lead delivery, jobs and incidental evidence. Prefer verified public graph data for relationships. Even an index request can fall back to a Lean probe. Do not expose whole tools on the strength of their names.
4. **Live capability drift.** Reconcile the dated 88-tool review with the then-served register and actual website identity. [CE-595’s map report](https://github.com/WillWhittakerDHP/Chalkboard/issues/47#issuecomment-8206681808) records the map deployment. It does not establish website access. Keep ordinary chat independent of a research assignment. Only use `guide` with an eligible verified assignment. `compared` distinguishes receipts without authenticating a claim.
5. **Intellectual company.** Design committees are allowed to help the design agent now. The first website release has no live delegation. Preserve the distinction between noticing an opportunity, proposing help, dispatching and bringing a result back. Later compare a fresh reader, Claude and a complementary team against a better question asked alone. Protect “just us,” unaided discovery and the privacy of the selected question.
6. **Rollout and reversal.** Identify repository touchpoints, first useful increment, dependencies, test evidence, cost controls and independent removal of the chat surface. Preserve [the existing build](https://github.com/WillWhittakerDHP/Chalkboard/blob/main/Lessons/build.py) and [lesson routing](https://github.com/WillWhittakerDHP/Chalkboard/blob/main/CascadeServer/deploy/files/lessons.caddy.tmpl). Distinguish qualified, unavailable and deferred operations. Leave the public site usable through an outage.

## 5 · Prepared JC-3.7 integration

**Ready for incorporation into [Chalkboard #43](https://github.com/WillWhittakerDHP/Chalkboard/issues/43) under its existing hold.** This text links the [companion](https://github.com/WillWhittakerDHP/Chalkboard/issues/43#issuecomment-8196835685), [Atlas and teaching](https://github.com/WillWhittakerDHP/Chalkboard/issues/43#issuecomment-8197018030) and [four activities](https://github.com/WillWhittakerDHP/Chalkboard/issues/43#issuecomment-8197209710) investigations. It does not authorize a launch. Keep the full operation matrix in §3 with this handoff. Transfer the implementation team’s final capability inventory at the verified edition.

### Proposed addition · Investigate the operations the companion can and cannot yet perform

**I and II · Mathematical inquiry.** Enter through an ordinary question. At consequential forks ask which operation on which object would make a new distinction possible. Include requests for unavailable instruments. Preserve the initial question and first intended operation before exposing a suggested tool when testing spontaneous demand. A study can identify an essential missing operation even if no renderer exists.

**III and IV · Language and instruments.** Reconcile every cell and additional capability in the delivered inventory against actual behavior. Investigate which verbs express the same operation across representations, which are compositions and which need genuinely different mathematics, authority or evidence. Give each proposed consolidation an awkward counterexample. Keep uncommon or presently unsupported cases visible. Account for all cells without requiring 36 separate live trials.

**V · Companion and investigators.** Compare spontaneous recognition, prompted discovery, in-chat substitution and actual execution where available. Include cases where restraint is best. Test whether knowledge of a colleague’s availability improves the question before recruitment. Challenge the companion’s temperament on fresh exchanges. Let Will alter an invented premise, remain there or end the excursion. Score intellectual fidelity, authorship, freedom and respect separately from mathematical productivity.

**VI and VII · Representation and boundaries.** Follow one claim through an Atlas reference, a sustained reading, staged teaching and a mathematical check. Change one premise or source. Which relationships survive? Which representations need updating? Preserve evidence, attribution, audience and edition. Mark missing facilities, simulated steps and proposed adaptations explicitly. A stub can establish recognition of a need. It cannot establish successful execution, usefulness of an unbuilt medium or proof of a mathematical claim.

**VIII · Integrated return.** For each material case identify the intended contribution, what was available, what was offered, what actually ran or was withheld, evidence of benefit or obstruction, cost and the strongest competing interpretation. Distinguish lack of opportunity from missed discovery, denial, failure and justified abstention. Return a reasoned disposition for each capability — retain, combine, split, build, investigate further or retire. Preserve one decisive niche despite a weak average. Use permissible observations and disposable fixtures, without new standing conversation logs.

Preserve all existing launch conditions, independent openings, protected evidence, separate E and F forks from frozen B and the requirement to start foundational Inquiry last. Do not prime those teams with the illustrative cases. Investigate the implementation delivered at launch. Do not build the missing tools under this addition.

## 6 · The design lead’s return

Return a single build-ready plan with the page states, assistant guidance, system boundaries, full operation-to-capability crosswalk, test cases, reversibility, proposed order of work and the handoff above reconciled against the implementation design. Include meaningful dissent and the case that would change each consequential choice. Avoid asking Will to manage reviewers or approve routine details.

**Preserved references.** Chalkboard-Companion-Design-Brief.md revision 2 governs long-term intent. Cascade-Front-Page-Companion-Brief.md revision 1 supplies the detailed first-release review, including the tool inventory and tested boundaries. This brief adds the visible inline composer, complete symmetric operation coverage, design committees and JC-3.7 handoff. If the documents differ on first-release scope, use these concrete landing-page and authorization boundaries. No future renderer is a prerequisite for launching an excellent conversation after separate authorization.
