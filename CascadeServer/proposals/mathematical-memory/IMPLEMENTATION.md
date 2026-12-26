# Cascade engineering plan

CE-41 proceeds alongside the genealogy hypothesis study. **CE-45 through CE-48 are provisional planning references.** After the study, rewrite the remaining program around its results. Reconsider scope, ownership, order, numbering and whether to combine, split or drop work. The questions and possible methods below preserve useful ideas without commissioning them or fixing acceptance criteria. Current release safeguards and Will’s authority remain in force.

Use fresh clones and workspaces from the current repositories. Coordinate shared interfaces and repository moves with active leads. Defer only conflicting changes.

| Commission | Outcome | Dependency |
|---|---|---|
| [CE-41](#ce-41--environment-identity-versioning-and-releases) | Environment identity, versioning and releases | Deliver names, versions and comparison tools independently |
| [CE-42](#ce-42--operations) | Callable operations for recurring work | Confirm the work still costs time |
| [CE-43](#ce-43--specialists) | Independent investigation and challenge | Start with current tools |
| [CE-44](#ce-44--mathematical-tools) | Discovery, composition and proof reuse | Use the delivered instruments as the baseline |
| [CE-45](#ce-45--root-genealogy) | Recover mathematics, test discovery and establish ancestry | Possible starting point: independent History trials |
| [CE-46](#ce-46--genealogy-in-the-environment) | Make successful methods available in ordinary investigations | Use only established ancestry |
| [CE-47](#ce-47--phase-d-readiness) | Assess readiness for applications | Explore what evidence an application would require |
| [CE-48](#ce-48--mathematical-unification-and-first-unified-edition) | Mathematical unification and first unified edition | Reassess timing and design after the study |
| Phase C | Judge the unified candidate | Separate commission after candidate verification |

## Exploratory genealogy

Continue exploratory research throughout, beginning with History. Investigate how observation, attribution and conditional assertion might contribute to Inquiry. Decompose each in turn. Test what Inquiry and Existence jointly supply to Organization and what else Organization requires. Examine inquiries over organizations and their states, transitions, History and Stress. Permit alternative roots, missing members and competing orders. Namespaces, locations and one proof’s dependencies cannot settle ancestry.

Use ordinary mathematical briefs for research, including CE-45, with pinned Lean revisions and isolated trials. When commit identities change, verify source digests, tool versions, build and coverage before reusing evidence. Try improvements as they become available. Develop a general capability before expanding an expensive search when it would materially improve that search.

**Responsibility for composition.** The lead decides which differences, reverse dependencies, apparent repetitions and failed constructions deserve further work. For a consequential objection, pursue the strongest nearby construction and identify what would make it possible. Bound the attempt by its mathematical promise and cost. If work stops, distinguish a defeated claim, an obstacle to one route, a missing instrument and an unanswered question. Apply equal scrutiny to a success that may have assumed its conclusion.

**When ancestry may be used.** Establish each relationship before relying on it for organization, application or consolidation. Require a Lean construction from explicit prerequisites. Inspect definitions, instances and supplied structures for the target or a disguised reconstruction of it. Show how to supply the prerequisites independently and check that the assumptions admit the intended cases. A conditional theorem remains usable wherever its premises hold. Keep its conditions visible and preserve alternative constructions. Independent work can proceed while unrelated branches remain open.

<a id="ce-41--environment-names"></a>
## CE-41 · Environment identity, versioning and releases

Deliver each part as it is ready.

### Names and ownership

**Chalkboard** is the research suite, reached through the Chalkboard and Chalkboard Ops connectors. **Cascade Scheduler** is an application, configured for District Home Pro, whose brand, addresses, settings and data are its own.

| Repository | Responsibility |
|---|---|
| `Chalkboard` | Research tools, investigators and services |
| `Cascade-Scheduler` | Cascade Scheduler |
| `Cascade` | Mathematics and editions |

`CascadeServer/config/landing.json` is the one place the server takes a repository's name from, beside the number that identifies it. A connector's label is set in each client, and only the Owner can change it.

### Releases and compatibility

Chalkboard and Cascade Scheduler are released independently. `software` in `VERSIONS.json`, and `release.json` in the Scheduler, hold each component's version, its paths and what others depend on. A release is the commit that sets the version. [`scripts/releases.py`](../../../scripts/releases.py) computes the version that the changes since then call for, refuses a lower one, and prints the table of releases. A component gets a version of its own when it has an independent consumer or compatibility boundary. Office configuration keeps its own revisions.

`lab_status` answers what is in use under `identity`: the adopted release, `main` as it develops, the served corpus with what it has done to the adopted release so far, and the deployed software with how far `main` is ahead of it. `workspace_status` says the same of a workspace.

The [comparison](#editions-comparison-and-automatic-migration) runs on the existing trees at each refresh. `get_active_foundation` names the **prospective edition** it describes. While every adopted declaration is classified the label carries the number the changes call for (`1.1.0-dev.<revision>`), otherwise the adopted number and a lower bound. `changes="all"`, or a development's name, pages through its table: what changed in the adopted release, then every declaration added, with digests. A label is an identity for work in progress and adopts nothing. `releases.py manifest` lists the modules such an edition would hold and refuses one that is not closed under import.

The generated Lean reference is `landscape`, `development` and `inspect_definition`, with the Atlas for reading in a browser. Each answer names its revision, build and generator, and each declaration says whether it is in the adopted release or added since.

`sweep_candidates` pages through every lead, and its `coverage` tells detected, retained, reachable, tried and verified apart.

A missing stage or an empty page cannot establish absence, and the answer says so.

Use CE-44’s delivered tools and Lean witnesses directly. Share source and build pins, declaration digests, evidence and unresolved cases across discovery and revision comparison. Test a relocation and a breaking or unresolved change through both. Also demonstrate a software-only release and detection of a stale workspace or deployment. Keep the naming work independent of these trials.

**Ordinary releases before unification** are mechanically possible. Every declaration of 1.0.1 is classified as unchanged and the corpus only adds, which calls for 1.1.0. Such an edition would hold the corpus as a second library beside the present ones, with its module root as it is, because its declarations already carry their final names. The module moves then come later as verified migrations. Whether to do this, and whether to lift the transition gate for it, is Will's decision.

### Implementation boundaries

The recommended boundary, for the replanning of application readiness and unification to test and Will to settle. No split is authorized. Keep each realization where what it must agree with is maintained:

| What | Home | Because |
|---|---|---|
| A Lean implementation with a theorem about that code | The mathematics | The proof is about the program itself, and both change together |
| A contract: the demand, its reference, workloads, and its premises by declaration and digest | The Bench | It judges implementations, so it can't live with one of them |
| Any other implementation, a database representation included | The application that uses it | Its data, schema and releases are the application's |
| Evidence about a case, and what was applied to it | The case bank | Exposure and blind reading are kept there |

Extract a library when a second independent consumer needs the same contract in the same language. Name it for the contract. A repository of all implementations would tie unrelated languages and releases together, and nothing consumes one today. A permanent branch would be an unsynchronized copy.

Correct parts do not make a correct whole. Whether they do depends on what the interface between them forgets: intersecting two warranted answers is exact, joining them loses answers, and reading "not warranted" as "warranted not" is false. Two exact ranges lose an error their sources share. Two transactions, each right alone, can leave a wrong count when they interleave. So a composition is an implementation of its own, tried against its own contract.

## CE-42 · Operations

Check runbooks against deployed services. Where recurring work remains, share callable operations for reconciliation, deployment planning, upstream and pin checks, and candidate evidence. Derive affected callers mechanically. Reuse evidence bound to the revision and tool digests. Bind plans to inputs, reject stale applications and check authority at execution. Return the Migration Assistant’s attention to mathematics affected by change as routine work becomes reliable.

Check that the landing path assesses the exact candidate against its current base, repeats checks after a base change and refreshes the server after landing. Measure archive growth during a real end-to-end run and limit retained checkouts per slot to the recent ones needed.

Use repeated steps in investigator trials to identify useful operations. Where investigators repeatedly assemble the same calls, expose the useful operation through existing interfaces. Candidates include tracing consumers of an open proposition, comparing alternative premises and repeating a weakening experiment. Reuse CE-44’s mathematical operations and checks. Avoid duplicate implementations.

## CE-43 · Specialists

Across Phases A, B and C and mathematical work in engineering, compare what specialists can do with what leads request, receive and use. Check whether Phase A can dispatch the Architect effectively. Try clearer assignments and cooperation among existing roles before adding a role. Identify judgments that still need a specialist.

Run small, comparable trials with the available instruments. Begin with ordinary instructions as a control. Vary one factor at a time where practical. Compare independent reconstruction with organizational cues reduced, an explicit request for common constructions, immediate disclosure of the full hypothesis and staged disclosure from independent reading to local proposal to whole genealogy. Use fresh investigators where exposure would contaminate a comparison. Record any cues that could not be hidden.

Give a second investigator a serious obstruction to overcome. Give another a successful construction to challenge for hidden premises, lost cases or an easier route. Include a plausible but false proposed ancestry and a genuine separation. A method that increases assent while overlooking these controls has failed.

Compare similar work with equivalent revisions, access and effort. Distinguish opportunities available, delivered, used and beneficial. Look for verified reuse, preserved exceptions, new constructions, premature dismissals, unsupported acceptance and cost. Check consequential differences on a fresh example. Revisit roles with Will after the first unified Phase C return and an ordinary post-transition A or B return. Keep no archive of past answers.

## CE-44 · Mathematical tools

CE-44 supplies the baseline instruments. CE-41 owns access, coverage and compatibility across revisions. Keep discovery gaps and promising methods visible to the genealogy study. Decide their permanent home after the study. A search hit alone cannot certify a migration.

Start with structural sweeps, opening leads, families, unfolding, statement and shape search, dependency inspection, Wanted analysis and Lean verification. Compare candidate improvements with existing search on the same examples. Show coverage, stale inputs, omissions and fallback behavior.

- Separate references in statements from uses in proofs. Look for arguments independently reconstructed inside proofs, including cases where statements differ. Suggest common constructions, factorizations, weaker hypotheses and missing lemmas.
- Group jointly required premises by construction. Keep alternative sufficient sets separate. Test translations, specializations and recovery of exceptions in Lean. Weakening can break a particular proof. Establish necessity separately at the claimed scope.
- Trace a `Wanted` to its consumers, assumptions of either sign, exact settlements, conditional results and equivalences. Seek shared or weaker premises, routes around them and consequences of either settlement. With background A fixed, if W suffices for H, test whether H implies W. Proving both directions characterizes the gap under A. Check proposed discharges independently of usage counts.
- Generate candidate ancestries and questions from current Lean before seeing the proposed genealogy. Compare them with ordinary search. Separate discoveries made by the tools from suggestions supplied by investigators and constructions the tools only verified. Reveal premises, alternatives, obligations and proofs progressively.

**Starting scope.** The History trials support fresh investigators checking proposed constructions, recovering exceptions and rejecting misleading claims in Lean. Discovery remains open. Exploration can proceed without release work or complete automation.

## CE-45 · Root genealogy

**Open questions for the study and its successors.** These approaches may be combined or tried independently.

### Recover mathematics and test discovery

Recover the B075 realization and composition trials, compression and matcher examples, and Claude’s periodicity (periodization) experiments together. Locate surviving Lean, scripts, branches and workspace material. Match by content across repository replacements. Recheck the original inputs where available and replay against current Lean. Distinguish recovered results, independent reconstructions, changed assumptions and missing evidence. Preserve verified mathematics through the ordinary research revision and identify useful missing statements precisely.

For returns, follow one continuous declaration path out of a subject and back. Recover the lemmas, constructions, counterexamples and exceptional cases the experiments uncovered. Trace what each crossing supplies. Extract a shared law where possible and replay its clients. Vary labels, dependency layers and hidden intermediates. Check whether apparent alternation survives without projection. Treat counts as leads. Keep source paths, proposed answers and prior trials away from independent readers until their first attempts.

Compare ordinary search, CE-44’s sweep and fresh investigators on the same pinned examples. Include both missed relationships, alternative premise sets, unsampled shared arguments and weaker laws. Test translations across definitions and carriers. Separate machine discovery, human invention and machine verification. Use isolated experiments and coordinate proportionate tool improvements before scaling a costly search. CE-41 handles access defects. Identify which improvements merit permanent support.

### Construct and decompose

Reconstruct History systematically and test the proposed ancestry across independent developments. Verify the search population, revision, adopted build, index freshness and omissions. Use five complementary approaches where informative.

1. Construct forward from proposed ancestors and isolate each prerequisite’s contribution.
2. Decompose backward from existing results and recover the earliest sufficient assumptions found.
3. Compare across developments for independently reconstructed arguments and common ancestors.
4. Withhold a proposed ancestor in an isolated trial and see what must be rebuilt. Repeated reinvention suggests a candidate. Prove the relationship separately.
5. Give a fresh investigator only the resulting statements and a new objective. Test whether the mathematics composes again.

After independent attempts, revisit the History union criterion and the minimal-member argument across Family, Support and Histories. Determine what suffices for the step criterion without closure under insertion or union. Test whether varying the allowed questions in one theorem recovers Rich, ground and step criteria. Check whether sibling results or supplied structures conceal the target.

### Challenge the reconstruction

Have independent investigators challenge successes and overcome serious objections. Include a plausible false ancestry, a real separation and a new objective. For a reverse dependency, isolate the consumed result, attempt an earlier derivation and examine alternative factorizations. For a special case, extract the common argument and recover the distinction. Check names and homes against mathematical content. Challenge every proposed root.

For a serious objection, identify the precise claim and the evidence against it, the strongest surviving construction found and the remaining obstacle. Name a useful, precise open proposition as a `Cascade.Wanted`. Prove the conditional result where worthwhile and seek weaker or alternative premises. Only a proof of the statement or its negation settles it. Keep questions that cannot yet be formalized in the investigation.

### Establish reproducibility

Replay on fresh examples with the proposed genealogy withheld. State which routes can be discovered, reconstructed or only checked after a hint. Identify reproducible inputs, witnesses, failure cases and limits for each successful method. Leave unsettled ancestry open.

Distinguish derivability from independent construction. Does the proposed ancestor merely move the work into a premise, isolate a reusable part, simplify the proof or generate a further development? Check whether a prerequisite is necessary within the stated scope. Measure proof size, declaration count and recovered dependencies separately. Count verified simplification even if all declarations survive. Consolidate equivalences at their proved scope.

## CE-46 · Genealogy in the environment

Which methods, if any, deserve permanent instruments? Use the study to choose what to build and what to leave experimental. Test them against held-out examples, missed relationships and misleading proposals. Reconstruct relevant ancestry at launch from current Lean. Show established routes, jointly required premises, alternatives and unresolved questions progressively. Keep suggestions distinct from verified constructions. Protect independent first readings and recompute affected relationships when sources change.

Compare ordinary opening leads with the proposed disclosure on fresh work. Test whether investigators recover more valid reuse, recognize misleading suggestions and extend the mathematics with reasonable effort. Use the results to improve navigation, composition, consolidation and organization. Test before reorganizing. Distinguish open mathematical questions from instrument gaps and revision or coverage defects when assigning follow-up work. Maintain no parallel authored genealogy or archive of investigative reasoning.

## CE-47 · Phase D readiness

Which boundaries would support reliable applications? The Bench already runs an implementation kept in another repository at a pinned commit. Repair what makes its verdicts unsafe there: a verdict depends on the one file named, so `trial status` still says `pass` after a file that implementation loads has changed. Record the digests of everything loaded, the implementation's repository and commit, and the premises of a ground by declaration and digest. Let a trial's demand be about a composition. Show in `bank_applications` which evidence meets which premise, which it withholds for the applications of CE-40, and let an application cite the trial run it used. Trace a permitted case through evidence, premises, Lean names and digests, an executable realization and its consumer. Check observations, alternatives, unanswered questions and reproducibility. Keep application links in the case bank and preserve blind exclusions and trial isolation. Phase D is a form of inquiry. Decide repository boundaries by what must be maintained and released together. Distinguish missing engineering from guidance. Recommend a specific repair or no build.

After review, verify links, digests, protections, registration and session support on the reviewed build. Only Will may open Phase D. This assessment authorizes neither launch nor inverse lookup.

## Rules for every commission

- **Authority.** [ENGINEERING.md §5](../../../ENGINEERING.md#5-standing-authority). Within the authorization given, use the [landing procedure](../../../ENGINEERING.md#landing-a-change) for verified changes and deploy only landed work. Will keeps what §5 lists: what Cascade asserts, consequential losses, edition adoption and exceptions, activating the edition arrangements, and new financial commitments. Nothing else waits for him.
- **Proportion.** [ENGINEERING.md §2](../../../ENGINEERING.md#2-how-to-work-here): the cost of a precaution matches the realistic risk. Use fixtures and negative controls for each mechanism, and let the real work exercise it. When the question concerns the effectiveness of an investigative method, use the smallest fair comparison that can answer it. Avoid permanent test infrastructure and routine repetitions for that purpose. Reuse builds and evidence. No model calls in infrastructure that organizes, examines or exposes the mathematics.
- **Results**. Every operation's result keeps apart whether it ran, what it established and what action is warranted under whose authority. Record inputs, revisions, tool digests, coverage and exclusions with the evidence. Bind plans to their inputs and refuse stale applications. A plan grants no authority. Retry only recoverable execution failures. A completed check that finds incompatibility has succeeded.

  | Release rule 1 | Meaning |
  |---|---|
  | Pass | The check established the expected result. |
  | Skip | Independent, documented grounds exclude the check. An unavailable test cannot justify its own exclusion. |
  | Fail | The expected result was not established. A required check that could not run, timed out or ran out of resources is a failure, with its reason kept. |
  | Owner exception | Only Will may authorize adoption despite an outstanding failure. The failure stays recorded. |

- **No historical thinking**. Nothing built or maintained here keeps, produces, serves or advertises earlier mathematical thinking, under any name. A change that adds a durable write, a tool, an index, a route or a population that investigators can reach accounts for it in the [structural checks](#what-ce-48-builds-on), or CI refuses it. Engineering evidence stays out of what investigators read.
- **Obsolete procedures.** A change that replaces a procedure removes the old one, its instructions and its tests. Nothing is reported separately about it.
- **Public by default.** Protect only credentials, third-party rights, and blinded evaluations while they need it (ENGINEERING.md §2).

## What CE-48 builds on

How the corpus tools work is in the [consolidation README](../../../CascadeMemory/consolidation/README.md), how the server runs them in [OPERATIONS.md](../../OPERATIONS.md), and how releases are made in the [runbook](../../../.claude/specialists/MIGRATION_RUNBOOK.md).

| What exists | Where |
|---|---|
| The comparison engine, its classes and recovery witnesses | [`compare.py`](../../../CascadeMemory/consolidation/README.md#the-comparison-engine) |
| Certified rename and relocation, and the consolidation routine | [`relocate.py`](../../../CascadeMemory/consolidation/README.md#rename-and-relocation-relocatepy-migratepy-renamemove), [`consolidate.py`](../../../CascadeMemory/consolidation/README.md#the-consolidation-routine) |
| The integration check on every change into `main`, with the transition gate | [`assess.py`](../../../CascadeMemory/consolidation/README.md#before-a-change-joins-main-assesspy) |
| The foundation's planned final organization, as a mapping σ checked against 1.0.1 without editing it | `CascadeMemory/consolidation/foundation-plan.json` |
| The served edition, its comparison with the last adopted one, residual questions and synchronization | [OPERATIONS.md](../../OPERATIONS.md) |

**Structural checks against historical thinking.** They run in ordinary CI, hold no historical material and ask nothing of Will. Everything CE-48 builds passes them.

| Check | Holds |
|---|---|
| `scripts/check_tree.py` | Every tracked path belongs to a registered directory with a current reader and an allowed class, and every text is registered by name |
| `scripts/check_guidance.py` | What an investigator reaches from the entry points is registered, exists, and leads to no engineering plan, removed directory or past revision |
| `CascadeServer/tests/surface_test.py`, `kept_words_test.py` | Every tool, route and parameter of the server is registered with what it reads, what it durably writes and whether that holds free text |
| `CascadeMemory/consolidation/configuration.py` | Every configured path exists, and an exemption ends with the material it covers |
| `CascadeMemory/consolidation/integrity.py` | The corpus carries no commission label in a module path or namespace and no docstring on a theorem |

A route none of them can close is reported as remaining exposure, not covered by a broader check that cannot run.

<a id="ce-48--edition-machinery"></a>
## CE-48 · Mathematical unification and first unified edition

**Proposed unification approach.** Revisit the package boundary, consolidation method and review sequence after the study. Evaluate the following design against its findings.

- One Lake package of mathematics in `Cascade`, with the corpus moved in, and the prefix substitution and the foundation's σ plan applied as verified migrations.
- Apply CE-41’s component boundaries. Verify consumer pins against the unified mathematics without assuming a separate implementation repository.
- No `BOOK/` prose in the unifying edition. Generated documentation is reference views of the Lean, with no historical summary.
- Run CE-41’s machinery on the unified candidate. Have the Migration Assistant check the manifest and closure, runtime bundle, kernel verification, protected-bank receipt, release table and proposed number through server jobs.
- A migration package and a release table that carry names, digests, classes and witnesses, and no account of why anything changed.
- Workspaces as `Cascade` checkouts, keeping the present provisioning (the current tree only), and provisioned from the server's refreshed build of `main` so that no workspace rebuilds the mathematics.
- Prepare the transition for activation by Will. Keep the gate in force until his decision.

**Timing.** Reconcile CE-40’s return, B075 and unresolved migrations against current sources. Match the registered release to its source and foundation plan. Keep the package move, prefix substitution and verified σ migration together. Repeat full comparison on the actual candidate. Use only established ancestry for genealogy-dependent decisions.

### Discovery and consolidation for every edition

The proposed design includes discovery in the preparation of **every candidate**, including the first unified edition. The Migration Assistant starts the pass before final comparison, numbering and Phase C review. No separate commission or Owner prompt is needed. If adopted, carry the procedure into the release runbook and server checks.

1. **Search the whole candidate.** Pin the source tree, dependencies, build and tool versions. Refresh the complete declaration population, family index and structural sweep. Run the whole-tree consolidation plan. Compare old with old, new with old and new with new across module boundaries, including adopted mathematics and recovered material. Reuse verified results where all inputs still match. Include leads already shown to investigators. A list of recent changes or unread notices cannot establish coverage.
2. **Investigate the relationships.** Group related findings and refer substantive questions to mathematical investigators. Use related, shape and pattern searches, Loogle and Mathlib where relevant. Check identity after unfolding abbreviations, equivalences, special cases, common generalizations, repeated constructions, shared proofs, unnecessary hypotheses, settlements and counterexamples. Use methods validated by the study and any available instruments. Include recovered mathematics and check coverage beyond sampled leads. Recover shared work across differences, check exceptional cases and test whether premises conceal the target. Require Lean evidence for each change. Preserve independent arguments and separating witnesses. A similarity score alone never justifies a merge.
3. **Consolidate and verify.** Apply supported merges in the candidate, complete warranted migrations by hand where necessary, redirect every affected caller and remove redundant definitions and obsolete bridges. Rebuild, check preservation and rerun discovery across the resulting tree until no actionable consolidation remains within scope. Keep changes requiring separate authority distinct. Recompute the comparison, migration package and edition number against the final tree. Adoption remains Will's decision.
4. **Check completion mechanically.** Use the existing manifest and generated comparison evidence to show coverage, before-and-after counts, verified migrations, retained distinctions and open or blocked families. Keep identifiers, digests, status codes and witness references only. No investigative narratives or historical search. Refuse readiness for missing, partial or stale coverage, skipped review of a substantive family, a failed migration or an outstanding required consolidation. An examined conjecture may remain open. No quota for discoveries or reductions applies.

**Acceptance.** Exercise the normal preparation path twice, including a later edition with an unchanged duplicate pair, a new cross-module equivalent, a genuine distinction and a plausible but unproved generalization. Demonstrate discovery, caller migration, preservation and correct retention. Show that skipping the pass or changing a relevant input invalidates readiness, and that an unchanged rerun introduces no further edits. Verify the checks on the full candidate before Phase C.

**Foundation-dependent families ([#2](https://github.com/WillWhittakerDHP/Chalkboard/issues/2)).** Carry the checked `foundation-plan.json` mapping through the edition machinery. Keep the families that wait on the foundation visible in residuals until a part of the foundation that they need is reopened. Recompute on that revision, verify any consolidations and dependent migrations with the comparison, and account for remaining distinctions. No change to adopted mathematics follows from scheduling this work.

**Three distinct acts**

- **Implementation** of comparison and release tools belongs to CE-41. Their use in unification and candidate preparation is provisional.
- **Activation** of the edition arrangements is Will's explicit decision. It ends the transition gate. Until then the gate and the existing Owner authority boundary stay in force. Once he activates, the ordinary execution that follows is authorized.
- **Adoption** of an edition is Will's. Phase C judges the candidate and its calculated number, and folds in or withdraws pending candidates such as `1.0.2-rc.1`.

## Editions, comparison and automatic migration

CE-41 implements these rules. The proposed unified edition would use the same rules. One mechanical capability determines the relationship between two revisions of the mathematics. Versioning, migration, consolidation, synchronization and toolchain compatibility are applications of it.

### What an edition is

- **Immutable and reproducible.** An edition is a tag of the mathematics, the runtime bundle it was built and checked with, and its entry in the version registry. Edition 1.0.1 remains reproducible exactly as it is.
- **The whole of `main`.** An ordinary edition is all of `main` at the selected revision. An exceptional exclusion is permissible where it is mathematically justified: a module whose formulation Phase C judges unsettled can be left out, provided nothing included imports it. The edition manifest lists the edition's library roots, and Lake checks the dependency closure by building those roots alone. The manifest is the only authored release artifact, and it records a decision, not an account of the mathematics.
- **Mathematics only.** The Audit, executables, benchmarks, controls, clients and tests are engineering components. They have their own versions and run against an edition. Changing them never produces an edition.
- **Adoption is Will's alone.** Once Will activates the edition arrangements (CE-48), changes to mathematics that appears in earlier editions become ordinary changes to the current mathematics, under the ordinary integration arrangements. Until activation, the whole of the existing Owner authority boundary stays in force. The integration gate below enforces that boundary mechanically. It does not replace it.

### The transition to one source tree

The destination is one Lake package of mathematics in `WillWhittakerDHP/Cascade`. Chalkboard remains the research environment.

**Why the two bodies can't share a module root before then.** Lean 4.36.0 (`src/Lean/Util/Path.lean`) resolves an import `A.B.C` to `path/A/B/C.olean` in the **first** search-path entry that has a directory `A/`, and never tries a later entry. Lake's own builds and the editor pass explicit import artifacts and succeed. Raw `lean` with `LEAN_PATH`, `lake env lean` and programs calling `importModules` fail, and Cascade's runner (`sandbox/elab.py`), `tree.py`, the dump and finder, and kernel replay all rely on `LEAN_PATH`.

**Until the unifying edition** corpus declarations already carry their final `Cascade.…` names, and corpus modules keep the root `CascadeMemory`. A corpus module's final path is its path with that first component replaced: `CascadeMemory.Support.Withdrawal` becomes `Cascade.Support.Withdrawal`. The corpus check refuses a collision between any final name and the foundation's planned ones.

**The unifying edition** applies the prefix substitution, an M1 move verified by the relocation tool, and the foundation's σ plan. It separates the engineering components and replaces the `BOOK/` prose with generated documentation. The comparison determines its number, and nothing is assumed in advance.

### Classes

The [engine](../../../CascadeMemory/consolidation/README.md#the-comparison-engine) gives every declaration of the earlier revision a class, or leaves it unresolved with its reason. It makes no model calls. Relocation, integration, synchronization, the edition comparison and toolchain trials all use it.

| Class | Meaning | Established by |
| --- | --- | --- |
| **M0** · identical | Same name, statement, definition and attributes, with unchanged defining context | Structural equality including the definition closure |
| **M1** · verified migration | Same mathematics under the verified mapping σ, subject to the attribute rule below | Check statement, body, defining context and attributes under σ |
| **M2** · checked restatement or strengthening | Recover the old mathematical use at its original scope by a recognized transformation | Pin the checked witness, endpoints, direction, assumptions and transformation at their revisions |
| **M3** · changed or removed | A demonstrated formal difference with no evidence of preservation. This does not demonstrate a change of meaning. | The comparison |

**Unresolved is a status, not a class.** It never becomes demonstrated preservation or demonstrated loss, and coverage says how many declarations are unresolved, by reason.

**Context counts.** Local structure, definition closure and proof grounding are reported separately. A declaration whose own text is unchanged while its defining context changed is shown as *locally identical, upstream changed*. A dependency's class is never propagated blindly, and the underlying change is reported once with what it affects. A change of proof alone doesn't disqualify M0.

**M2 is directional.** The new declaration must supply what the old one promised, at the old scope, with every binder and instance constraint accounted for. Record whether recovery is one-way or checked both ways: only the latter warrants interchangeability at that scope. A bare equivalence between proved conclusions is no such evidence, and a failed search proves no inequivalence.

**Axioms, computability and attributes.**

| Change | Treatment |
| --- | --- |
| An axiom outside the standard three | Refused by the corpus check, as now |
| An additional permitted axiom (for example, a theorem that now uses `Classical.choice`) | Reported. It raises the comparison to at least minor. |
| A definition loses computability, or its `decide` or evaluation behaviour changes | M3 by default, because a consumer that evaluates it breaks. Will may rule an exception, as he did for `Question.field` in 1.0.1. |
| Attributes differ under σ | M1 with attribute changes, which counts as minor |
| Proofs | Not part of the class |

**The endpoints decide.** The class comes only from comparing the two endpoint revisions. Intermediate history supplies evidence for relating the endpoints (σ, recovery chains), never a class. A definition that is changed and later restored between two editions comes out as M0.

**A matching digest is a lead.** Suppose a declaration disappears and exactly one new declaration has its structural digest. That proposes a mapping. The proposal is verified like an intentional rename before it counts, and until it passes the declaration stays unresolved. Structural identity alone cannot establish intended succession.

### Migration evidence and its composition

The mapping σ is computed from the two endpoint revisions: from structural digests and, for M2, a checked recovery witness that elaborates against both. Nothing is recorded per integration. What the endpoints leave ambiguous is unresolved, and is settled by a checked witness when the edition is prepared.

| Between the endpoints | Resolved mechanically? |
| --- | --- |
| A declaration renamed twice | Yes, as one rename |
| Two declarations merged into one survivor | Yes, for references: σ is many-to-one. M1 where the digests were equal, M2 where the merge rested on checked recovery at each original scope. |
| A renamed declaration later restated materially | σ, yes. The class comes from the endpoints: M3 unless checked recovery connects them or required evidence remains unresolved. |
| A module split and its declarations distributed | Yes. Moves are per declaration, and an import of the old module maps to the set of new modules. |
| A name reused with a different meaning | Deliberate reuse is permitted. The map marks the name as **reused**. A reference to it is never migrated automatically across an incompatible reuse, and it is always reported. |
| A workspace spanning several changes | Yes, for its references to `main`: σ is computed from the workspace's pin. Its own new names are checked against names introduced since. Conflicting edits are reported, never merged automatically. |

**What an edition promises to a consumer of its migration map.** Every name of the previous edition falls into exactly one of these:

- **unchanged** (M0);
- **moved** (M1): source that refers to it migrates mechanically and elaborates to the same mathematics;
- **restated or strengthened** (M2): cite the direction and checked recovery. Migrated proofs may need repair, and the converse may fail.
- **changed or removed** (M3): σ shows any successor name, with no mathematical promise;
- **reused**: never migrated automatically;
- **unresolved**: an edition cannot be numbered while any remain.

The promise concerns names, statements, definitions including their defining context, and attributes. It does not extend to consumers' proofs beyond M1.

### The version number

The proposed number is calculated from the edition comparison, over a fully classified domain:

- **Patch:** every declaration of the previous edition is M0, and nothing is added. Proof repairs, toolchain-forced repairs and documentation may change.
- **Minor:** additions, M1 migrations, newly required permitted axioms and attribute changes.
- **Major:** any M2 or M3 among the previous edition's declarations, including lost computability unless Will rules an exception.

While anything is unresolved, no number is calculated. The report gives the lower bound the resolved items establish instead. Builds remain `X.Y.Z+lean<version>`. Changes introduced and eliminated between editions have no effect on the number.

**The first comparison's population** is 1.0.1's mathematics. It excludes the declarations of the `Audit`, `tests`, `controls`, `bench` and `clients` components, and includes `Cascade.Cases`. Including a declaration obliges the comparison to account for what happens to it, not to retain it.

### Automatic migration assessment

Changes to the mathematics are assessed whatever kind of commission made them, by two observers. In this repository both run now, and after the unifying edition they run in `Cascade`.

- **Before integration**, a required check on every change into `main`. Compare the exact proposed commit with the main revision it would advance. Recompute on a changed base and bind the comparison record to both inputs.
- **After integration**, the server's refresh on any of these:
  - an advance of `main`;
  - a change of the adopted edition or foundation build;
  - a Lean or Mathlib change;
  - a change to a generator, extractor or configuration.

  This catches advances in either repository until the unifying edition, and changes that alter elaboration with no change to mathematical source. It refreshes the comparison against the last edition and publishes the migration evidence to workspaces and dependent facilities.

Publishing a workspace to `lab/*` is not integration. Such work is examined at synchronization and on request. An addition, or an M0 or M1 change whose migration is complete inside `main`, produces a comparison record and nothing else.

**Integration is refused for:**

- the existing corpus checks: build, transitive `sorry`, non-standard axioms, duplicate homes, commission labels, final-name disjointness;
- a caller in `main` that no longer elaborates;
- a declaration cited by external evidence (bank, review, receipt) that disappears or changes name and is neither found by the comparison nor stated in a commit message as moved or removed;
- a comparison that is unresolved for the change itself;
- until activation, any M2 or M3 change to a declaration of the adopted release outside a candidate.

**Visible, not blocking:**

- M2 and M3 changes after activation;
- added permitted axioms and computability changes;
- affected workspaces, instruments and consumers;
- open residual questions;
- reused names;
- σ ambiguity.

**Residual questions.** What the engine cannot settle becomes a residual question, keyed by the declarations involved and the digest of its evidence. Recomputing a comparison on the same inputs returns the stored record. A push that leaves the evidence unchanged inherits the question's state, and one that changes it supersedes the question. An interrupted job leaves the earlier record in place, marked stale. A settled question is never raised again on unchanged evidence, and a specialist's own revision passes the same check as any other.

An eligible question goes to a fresh specialist suited to its kind:

| Unresolved question | Specialist |
| --- | --- |
| What should this construction be called? | Lexicographer |
| Is this the intended successor to an earlier declaration? | Lexicographer |
| Can these formulations be proved equivalent? | Formalizer |
| Does the replacement preserve what we needed? | Critic |
| What reasoning depends upon this distinction? | Architect |
| Why does this no longer compile or execute? | Migration Assistant |
| Can this be carried into the next edition? | Migration Assistant |

The Architect's route stays dormant until a producer can identify that question. M2 and M3 effects, outrun reviews, sweep leads and dependency counts alone never create assignments. Any mechanical operation may reuse the kind, key and bounded packet.

**Expertise is not authority.** The route never grants operational authority. Each routed specialist has its own participant ID, with the question key as purpose, under the dispatcher's commission and within its authority, and the packet is filtered by what both may see. It works only in the dispatcher's workspace, and its work reaches `main` under the ordinary merge rules. A question of another kind is returned as a referral, and an engineering operation is named as a warranted action. When dispatch is unavailable the question stays open and visible, and nothing is treated as settled because nobody looked.

### Synchronization

A workspace stays pinned to its revision until its investigator synchronizes or rebases. Synchronization computes σ from the pin to the target and presents a plan before changing anything. The plan shows what σ rewrites, and what it cannot rewrite: edits to declarations that `main` also changed, names the workspace introduced that `main` has since taken, and references to reused names. Applying the plan is a verified operation by the same engine. Active work is never rewritten silently.

### Toolchain changes

A Lean or Mathlib change is a change of build input with the mathematical source held fixed. The same events apply.

**Where the defining context stops.** Follow Cascade-owned definitions transitively across modules and repositories. Stop at the first external constant from Mathlib or Lean (including Init and Std). Record its qualified name and structural type digest at each pinned dependency revision, including instance arguments. Use the pin to reproduce the observation. A pin change alone changes no Cascade class. Check proposed upstream renames under σ before treating them as compatible.

**What the trial checks.** Hold Cascade source fixed, build against both pins and compare the facts. All M0 is the expectation to test. The same name and type can conceal a changed operation. Keep upstream implementation and proof changes out of Cascade’s structural digest. Report each relevant upstream change once per trial, with affected declarations, scope and exclusions available on demand. Include indirect effects through an unchanged external wrapper where observable. Proof-only churn is a toolchain observation. Preserve the separate axiom and attribute checks.

- Recheck affected uses when an interface changes. For a changed implementation, inspect the relevant obligations, including reduction, executable consumers, instance selection and relied-on mathematical specifications. Reuse build, replay and evaluation evidence. A successful compile alone cannot establish behavioural preservation.
- If the relevant checks establish compatibility, retain the Cascade endpoint class. Upstream churn alone never forces an edition increase. Report finite observations at their tested scope. When a required fact cannot be checked, leave affected items unresolved, with the missing evidence named. No silent M0 and no final version while unresolved.
- A demonstrated change to a Cascade commitment follows the ordinary comparison and version rules, even with identical local syntax. In particular, changed evaluation or lost computability defaults to M3 subject to Will’s existing exception authority. Do not propagate that class automatically to all dependents.
- **Residual questions** required for the toolchain trial follow the same eligibility rules in the engineering session. Report other changes without dispatch.

The weekly detector ([Routine 6](../../../.claude/specialists/MIGRATION_RUNBOOK.md#routine-6-watching-upstream)) emits only the event. It confers no deployment or adoption authority.

### What the machinery reports about itself

The comparison records and residual questions generate a report for each edition interval and each application (integration, synchronization, edition, toolchain). It shows how many items were settled mechanically, how many required a model (sent, answered and actually settled told apart), and for each the obstruction, the specialist's label and the disposition.

A specialist answers with one label (deterministic remedy, judgment-dependent, premise disputed or question reframed) and one disposition, through a call that takes no text. Missing labels are unknown. Only recurring, settled obstruction–remedy pairs with a reproducible deterministic remedy suggest an operation. Counts are of items, not tokens, workers or cost, and are leads, never scores.

### Responsibilities in edition preparation

| Who | Responsibility |
| --- | --- |
| **Phase C** | Judges from the comparison against the last edition whether to recommend an edition, and what it includes or exceptionally excludes |
| **The Migration Assistant** | Once authorized, invoked by the edition machinery. It prepares and checks the candidate (branch, build, kernel checks, runtime bundle, registration), produces the comparison and the migration package, and computes the proposed number. It never judges meaning. |
| **Will** | Adopts, and rules on exceptions |

## Names

**Mathematical names.** Every maintained declaration lives in the `Cascade` namespace, whatever its standing. The adopted releases' `Form`, `Organization` and other top-level namespaces move under it in the unifying edition. A declaration's name expresses its mathematical identity, so adopting it never renames it. One project root also keeps Cascade's names from colliding with Mathlib's as Mathlib grows.

**Module paths are locations.** They are relocatable by verified migration and carry no compatibility promise. A module move is an M1 change and appears in the migration map. Modules are the unit of adoption, and of any exceptional exclusion from an edition.

**An edition** is an adopted, immutable and reproducible revision of the mathematics, and **the current mathematics** is `main` at its current revision. *Foundation* and *corpus* stop naming separate bodies at the unifying edition. A declaration's standing is then computed against the last edition (in it and unchanged, in it and changed since, or added since), never encoded in its location or name. "Registry" alone names `VERSIONS.json`. The store of commissions is always called the commission registry.

**Environment names.** Chalkboard is the suite. Its Laboratory (`CascadeLab/`) contains the ToolBox (`toy`) and Bench (`trial`). The Atlas, Library, commission registry and research server retain their distinct functions. Cascade Scheduler is an application. Its name makes no claim of formal verification.

**Stable identifiers.** Preserve the Lake package `cascade`, Python package and commands of `cascadelab`, and operational tool, permission, service, connector, workspace and agent identifiers wherever callers, grants or stored records depend on them. Change display names independently.

**Generated documentation** is versioned by its inputs: the revision, the build and the generator version. An edition's documentation is regenerated from the edition. The bytes of released archives never change.

**Pins.** A Lean or Mathlib change with identical mathematical sources is a build of the same edition. A port that changes statement digests reopens the reviews it touches. The Laboratory, runtime, server and site carry component versions or deployed commits, and a change to them never produces an edition.

## Proposed handoff for the unified edition

Give Phase C the verified candidate, comparison, coverage and open questions. Will decides activation, exceptions and adoption separately. Consider the reviewed build for application trials and the findings for specialist reassessment.
