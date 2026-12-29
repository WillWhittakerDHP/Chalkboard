# JC-3.4 independent verification · E21

Run 8183999931 · CE-592 · investigator-2 · 29 December 2026

The tests use private copies, synthetic inputs and local processes. The remote evidence branch remained at 617620108ab8b6445d02a199497ad2cd5096e120 at pickup. No shared source change, release decision, deployment, PR or Actions run is part of this evidence.

## Lean follow-up

All five [mathematical files](math/Argument.md#lean-verification-on-29-december-2026) passed the independent checks. See [verification.json](math/verification.json) for the exact private base, proof restrictions, file hashes and receipts. The instrument results below remain tied to the original E21 pins.

## What the results establish

| Pin | Result | Limit |
|---|---|---|
| [Cut](https://github.com/WillWhittakerDHP/Chalkboard/commit/742827ae92f1a1bfcf7787de998cbbff5adfb9bc) | Every one of 450,560 four-vertex cases agreed with independent deletion and witness checks. | Loop-free directed graphs, all disjoint nonempty endpoint assignments. The CLI has a separate acyclicity rule. |
| [Gateway](https://github.com/WillWhittakerDHP/Chalkboard/commit/16051c2998bab5862bf591b4f81669a96c9cb619) | Explicit receipts 15/15, changed inputs refused 90/90, fresh checks 15/15. Each dispatch wrapper passed 54/54 switches. Word, scope and view tests passed 50/50 rotations. | Prospective metadata stays stale on same-key rename. A forced retirement changes one addition to three rows. Search can show families from an unmarked checkout index. |
| [Policy](https://github.com/WillWhittakerDHP/Chalkboard/commit/f7306c38b9d9460dafeaac50996b0857f0f71af6) | 9 upstream tests and 36,864 closed cases passed. Static inputs with distinct index identities behave as expected. | Four incorrect admissions after a checked link moves. Mixed file and dump options raise an exception. Legacy editions rely on publication as a unit. |
| [Landing record](https://github.com/WillWhittakerDHP/Chalkboard/commit/b0420c1b2a13bcbe580fb577ea84d87c96171a04) | Seven focused upstream tests passed including an acknowledged move and stale GET. | Two extra schedules misreport a completed move after a lost response and stale GET. Both recover on retry. |

For the cut, each vertex may be a start, goal, kept, or removable. There are 110 assignments with both ends nonempty for each of 4,096 graphs. The 16 numbered rows in cut/allends.log give block, total, disconnected (85,504), protected-only reachable (331,264), unique positive minimum (32,256) and tied minimum (1,536). Other suites overlap. The two original suites total 32,782 and include coincident ends. The expanded suite adds 10,000 seeded larger cases and 5,942 ordered parallel-arm cases. Every path must be simple, correctly oriented, and use actual edges. Finite cases require a minimum deletion and equally many paths with distinct cut hits and no shared removable vertices. An impossible cut requires one all-protected path.

The gateway harness uses the two in-process dispatch wrappers and the actual gate. SDK, permission, registry, job execution, ancestry and ancillary services are simulated. The edition replay dispatches 779 calls per variant. The words replay dispatches 360. A stale comparison origin can be preserved as a separate field. The private remedy uses one comparison object and the served stamp for display. The checkout fallback and detached sweep still lack a separate basis tag.

The policy fixture gives each dump a different unit key, matching FACTS metadata and immutable edition contents. Both stationary editions refuse E. Changing the parent link after validation leads to admission for explicit facts and dump, both ways. Resolving the three paths early worked for this fixture. In-place changes require using the very bytes that were checked. Identical, unkeyed test indexes with different synthetic rows do not establish equivalence for real keyed builds. The broad policy regression log is historical evidence. The portable replay covers the focused fixture and upstream policy suite. Lean compilation in the file-mode fixture is simulated.

The landing controls use a disposable Git remote and a loopback stand-in. Test outcomes describe the records returned. The compound tests pass when a false refusal has been observed and recovery confirmed. Read landing/compound.log alongside controls/verified.log. The draft in controls/control.diff combines two separate private experiments and has no integration authority.

## Reproduce on Linux

Use an existing local checkout at each linked pin. No repository downloads are built into the kit. The scripts verify the required source files. Run the following from this directory using Python 3.12 and, for the landing fixture, Git and OpenSSL.

```sh
sha256sum -c SHA256SUMS
(cd cut && bash replay.sh /path/to/cut/CascadeMemory/consolidation/dependencies.py)
python3 -IB replay.py gateway /path/to/gateway
python3 -IB replay.py policy /path/to/policy
python3 -IB replay.py landing /path/to/landing
python3 -IB math/LocalBudgets.py
python3 -IB math/SharpSlack.py
python3 -IB math/IndependentTables.py
python3 -IB rename/compare.py /path/to/4db5228e /path/to/f1092260
```

Keep the graph test local. Both drivers require the exact corrected file. The shell limits each comparison process to five seconds and 256 MiB. No live service or source checkout writes are needed.

## Mathematical claims and evidence

Read math/Argument.md for the local criterion and the precise converse that fails. The compactness client copies target 4db5228eb597eb19c843fc273cb6c8662a1bfa70. The namespace comparison checks f1092260282e555f7d6794ed646fc0b98f2f9866 against 4db5228e. Its 14 named declarations, two open directives and one qualification exhaust the substantive lexical changes in four files. The test does not independently elaborate generated instances.

[Cut evidence](https://github.com/WillWhittakerDHP/Chalkboard/issues/40#issuecomment-8196913309) · [State response](https://github.com/WillWhittakerDHP/Chalkboard/issues/40#issuecomment-8196974255) · [Policy and landing](https://github.com/WillWhittakerDHP/Chalkboard/issues/40#issuecomment-8197029730) · [Gateway](https://github.com/WillWhittakerDHP/Chalkboard/issues/40#issuecomment-8197048827) · [Mathematics](https://github.com/WillWhittakerDHP/Chalkboard/issues/40#issuecomment-8197108927)
