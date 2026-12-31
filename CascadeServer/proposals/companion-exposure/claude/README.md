# CE-598 · Claude Messages leg

Participant `claude-1`. Issue 50. Read `JOINT_CLAUDE.md` first: it is what the Claude leg holds after the exchange with Codex. `INITIAL.md` is the independent interim return, fixed by digest before that exchange.

| File | What it is |
|---|---|
| `INITIAL.md` | Interim return: what was learned, what is blocked, what to do next |
| `JOINT_CLAUDE.md` | The Claude half of the joint return, after the reciprocal challenge |
| `FREEZE.md` | The comparison as frozen before any output was inspected, with predictions |
| `NOTEBOOK.md` | Chronological record of every run and every change after the freeze |
| `pack/` | The test pack. Standard library Python, no installation |
| `pack/fixtures.json` | Cases, rules, gates and texts. Every classification is human-supplied and marked |
| `pack/fixtures/evidence/` | The pinned evidence collections, reviewer keys and adverse variants |
| `reference/claude_spec_map.md` | What the Claude documentation says, page and heading after each claim. Nothing in it was observed |
| `reference/companion_trace.md` | The companion as deployed on 30 December 2026, each fact tagged with how it is known |
| `results/dryrun/manifest.json` | Every first-turn request of the matrix, built without network, with byte accounts |
| `results/helper/` | Helper-track records, judgments and `TABLES.md` |
| `results/api/` | Does not exist. No Claude API call was made (Will's decision, 31 December 2026) |

## Run it

**The `api` commands are not to be run as things stand.** On 31 December 2026 Will decided against any cost above his current account, and Claude API usage is always charged on top of a subscription. The commands stay for the case that he reopens it.

```
cd pack
python3 run.py plan                                   # no network: builds every request
ANTHROPIC_API_KEY=... python3 run.py account          # models, token counts of each standing package
ANTHROPIC_API_KEY=... python3 run.py probes           # documented native examples, each with one part removed
ANTHROPIC_API_KEY=... python3 run.py skills upload    # two custom skills; ids kept in ~/.ce598-claude-state.json
ANTHROPIC_API_KEY=... python3 run.py exp1 --track api --model claude-haiku-5-5
ANTHROPIC_API_KEY=... python3 run.py exp2 --track api --model claude-haiku-5-5
ANTHROPIC_API_KEY=... python3 run.py judge --track api --judge claude-sonnet-5-6
python3 run.py tables --track api
ANTHROPIC_API_KEY=... python3 run.py skills delete    # removes the retained provider artifacts
```

Every billed command also needs `CE598_CAP_USD=<approved total>` and refuses to run without it. Each request reserves its worst case first, on disk, so the cap holds across runs, continuations and unknown outcomes. Container time is not a token cost and is not counted. Keep `--workers` at 1 or 2: reservations of parallel requests add up. `python3 pack/test_api_loop.py` checks the loop and the cap against a local stub, which is evidence about this code and not about Claude.

The `api` track is untested against the live API: no credential existed when it was written. Expect to repair small things on first contact, and record each repair in `NOTEBOOK.md`.

`pack/explore_exchange.py` and `pack/helper_skill_analog.py` hold the exploratory runs made for the exchange; each is entered in `NOTEBOOK.md`.

The `helper` track (`--track helper --model haiku|sonnet`) drives headless Claude Code. It needs a signed-in `claude` on the path. It is a different agent product: the harness adds an environment block, a model line, a token counter, session context, the date and an attribution note to every request (listed in `NOTEBOOK.md`). It can express arms A, B and the `system` channel of E only, and certifies nothing about the API path.

## Tracks and cells

Twelve primary cells: arms A to F on Experiment 1 and on Experiment 2. On 30 December 2026 none has an `api` result. Arms A, B and E have helper results. Arms C, D and F need native API features. Arm D over a real Chalkboard MCP endpoint is blocked on a provider-reachable, scoped, read-only fixture, which does not exist and may not be built from production.
