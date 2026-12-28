# Matching what one piece needs with what another supplies

**Verdict.** On the known pair the script finds both halves and leaves a person the arithmetic and one change of words. Run fresh over 51 open statements it proved nothing. Finishing its proposals by hand gave a second route to `B4.Blocker` and one easy implication between two open statements. Keep it as a short list for an investigator.

## What was built
`Engine.lean` loads all 2,224 corpus modules and the editions in one Lean process (4 s to load, about 15 s to index).
1. Index each theorem by the constants in its conclusion and premises, unfolding our definitions three deep, weighted by rarity.
2. Rank supplies against a need.
3. Try each in Lean: conclusion equals goal; one side of an equivalence; or both assert a witness of one type (premises and clauses become obligations).
4. Close obligations by routine tactics, then by one further supply.
5. Only a kernel-accepted proof without `sorry` counts as proved.

An early version "proved" a false link through a recovered `sorry`; step 5 is essential.

## Calibration
Not blind: I had read `Join.lean`, and I repaired the engine when it failed on this pair (filling `Finset.univ`, taking 1 for a leading `∃ c : ℕ`, opening `∃` in premises). Pool: 22,186 theorems, without S1 and S2.

| Item | Rank | Result |
|---|---|---|
| `B3.New.list_settles_what_lasts` | 47 (10th of those that typecheck) | links; `B4.pairs_of_strategy` found for its main premise |
| `B5.Compare.exists_lasting_cubic` | 2 | links; pairs premise found; only arithmetic left |
| Planted false ancestor | 1 | links, leaves `Subsingleton X`; not accepted |
| Planted renamed equivalent | 827 | missed |
| Two planted links, different witnesses | 1, 2 | each leaves the other's clause; join refused (`not_both` proved) |

- A person still supplies the arithmetic and, for B3, the passage back to `SettlesPresent`.
- `Replay.lean` completes both routes. The B5 route is not in the hand join.
- Mathlib's `exact?`, unchanged, fails on the whole need but finds `pairs_of_strategy` for the isolated premise.

## Fresh run
**Open statements** (50 `Wanted` and `B4.Blocker`; 22,228 supplies)

| Step | Count |
|---|---|
| Need–supply pairs ranked | 51 × 22,228 |
| Tried in Lean (first 500 each; negation, first 15) | 25,500 + 765 |
| Well typed, all recorded as proposals | 53, for 9 needs; none for the negations |
| Proved by the script | 0 |
| Completed by a person | 2, both for `Blocker` |
| Dead ends | 7: they need a fourth power below a cube, false at 7 states (`fourth_power_gap`) |
| Needs with no proposal | 42 |

S1 and S2 also give cubic lists. They ranked 90 to 268, were tried, and did not typecheck: they use their own strategies and readings. That is a miss (argued, not proved).

**Open statements against each other**: 2,550 ordered pairs, 64 well typed, 0 proved. Most match an unrelated `∃ c : ℕ`. One is real: `next_support_polynomial` gives `next_support_quasipolynomial`. I proved it (`OpenPair.lean`); the corpus states both without this link.

**Hypotheses of the 16,821 corpus theorems**

| Step | Count |
|---|---|
| Explicit hypotheses | 14,912 |
| Mathlib vocabulary only, not examined | 6,666 |
| Looked up | 8,246 |
| Candidates / well typed | 2,253,562 / 139,369 |
| Hypothesis always true | 0 |
| Hypothesis never true | 2, both deliberate counterexamples |

The detector found a planted redundant hypothesis but missed a planted impossible one written with `≠`.

Of 3,823 hypotheses headed by one of our predicates, 3,118 have a supplier and 705 (317 predicates) have none. They give 41,809 composable pairs, 39,457 never used together. I read 20 at random: none useful.

**Not examined**: supplies ranked below 500; 2,674 private theorems; generated lemmas; 210 theorems whose check ran out of resources; links needing induction or more than two supplies.

**Useful to an independent user**, as I judge: 2 of 119 recorded proposals, the B5 route and the open pair; the B3 route repeats the known join.

## Three failures and what they lack (`Missing.lean`, proved)

| Proposal | Smallest missing proposition found | Worth |
|---|---|---|
| `interval_worst_case` ← recursion for `Settleable` | `Pivot`: some one comparison lowers the largest open boundary, whichever way it falls | equivalent to the open statement |
| `finite_homomorphism_preservation` ← `exists_tables_of_posEx` | `TableForm`: a preserved sentence agrees on tables with a positive existential one | equivalent |
| `single_case_le_five_bits` ← `three_cases_decide` | `Merge`: where three cases decide, one does | equivalent |

Other open statements unlocked by any of the three: 0 (153 pairs tried, single links only). So these proposals restate the difficulty; only `Pivot` makes it more local. The recursion for `interval_worst_case` was my choice: the script offered 26 other restatements.

Computed: `interval_worst_case` holds for every interval with n ≤ 4 (3,938 regions at n = 4) and on 107,490 random small regions of the 5- and 6-cubes (`interval.py`, `interval_random.py`).

## Incremental run
Two trials, two needs, first 60 supplies.
- Adding the B3 theorem: clean and incremental agree on its 2 new links. Seven older links changed which of several copies was named as second supply, because rarity weights moved.
- Adding `B4.pairs_of_strategy`: the clean run finds 2 new links. Testing only the new theorem against needs finds 0. Retesting stored open obligations as well finds both, and 7 valid alternatives.

So an incremental run must keep open obligations. It took 4 to 7 s against 24 s, plus about 15 s of indexing that is not yet incremental.

## Recommendations

| Function | Recommendation |
|---|---|
| Closing one isolated obligation | use as supplied (`exact?`) |
| Ranking supplies for a need | combine existing operations: constant index and shape search |
| Trying a link and listing what is left | extend: keep `link`, with the kernel check |
| Storing open obligations and retesting them on each new result | build, small |
| Matching across private vocabularies | leave to investigators; one proved comparison per edition helps more |
| Arithmetic on bounds, choosing the missing proposition | leave to investigators |
| Listing composable pairs; redundant-hypothesis sweep | discontinue |

## Files
`proposals.jsonl` (119 records: names, direction, substitution where recorded, premises, obligations left, replay), `composable.jsonl`, `replay.sh`, `allhyps.sh`, `run1.sh`, `logs/`.

## Exposure
A folder listing and a line count showed names and sizes of other folders under `fixed` and `chk`; none was opened. I read one Mathlib file. The session showed a memory index and task titles, unused.
