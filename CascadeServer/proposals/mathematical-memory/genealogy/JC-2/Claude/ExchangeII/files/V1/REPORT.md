# Verifier V1: editions B1 (acts) and B2 (telling apart)

All my Lean has no sorry and standard axioms only.

## 1. Does the theory do the work?

**Sample rule:** theorems 4, 11, 18, 25, 32, 39, 46 of the ledger (every seventh). **Evidence:** the edition theorems each recovery reaches (`d1.txt`, `d2.txt`), then the proofs.

| | B1 | B2 |
|---|---|---|
| 4 allResolve_iff_partIssue | `shows_iff_post`; the act is an inert relation | `meets_heard_iff`, real |
| 11 resolves_pair_iff_allResolve_cells | `shows_next`, real | pooling law, real |
| 18 isUpperSet_iff_exists_sufficient | direct construction, words translated | `upper_iff`: the statement moved into the theory |
| 25 needed_iff_cells | `shows_next`, real | pooling law, real |
| 32 allBut_kWitnessed_iff | direct count | `allBut_arity`: the statement moved |
| 39 resolves_iff_hits | `standing_mem_iff`; the original argument generalized | `met_held_iff`; same |
| 46 mentionSome_down | one line | one line |

**Count.** I count a recovery as essential if it reaches a general law about the central object that is neither an unfolding, nor the sample statement moved, nor covering or linear algebra. B1: **24**. B2: **26**. The rule involves judgement; allow two or three either way.

In B1, blocking, effects or composition matter in only 14 of the 24. In the other 10 the act never blocks and changes nothing, and `Cov`, which mentions no act, carries the proof. In B2, 13 of the 26 use stage 1; the rest use groups, which B2 proves equivalent to acceptable answers. `list_of_pairs`, said to do "most of the work", is reached by three recoveries.

## 2. Capabilities

M met, P partly, – missing. "→" means supplied here from the edition's own theory; every trial was easy.

| | B1 | B2 |
|---|---|---|
| 1 | M | M |
| 2 | M, but `status` is unconnected to acts | – → |
| 3 | P (no example) | P (claims M; no example) |
| 4 | M | P → |
| 5 | M | – → (claims M; no two-response example) |
| 6, 7, 8, 10 | M | M |
| 9 | M | – → |
| 11 | P | P |
| 12 | – → | – → |
| 13 | P → | P → |
| 14 | P | P |
| 15 | – → | – → |
| 16 | P → | P → |
| 17 | – → | – → |
| 18a | P → | P → (claims M; no theorem about fixed choices) |
| 18b | M | M |
| 18c | P (claims M; uses the original link definitions) | P |
| 18d | – → | – → |
| 19 | – → | – → for tests; blocked for changes with several results |
| 20 | – → | – → |

- **12.** `Solve.lean`: a procedure returning yes, no or gave up; it answers when the bound is at least the number of cases. Soundness is proved in each theory (`solve_sound`).
- **16.** B1 gets a general criterion for the original value (`origin_iff`). B2 already had a recursion (`B2Origin`).
- **20.** Neither edition can say what a run answers: B1's plans carry no reply, and B2 has no function returning a plan's answer. I added one to each.
- **14** and **11** I did not try to complete.

## 3. New consequences

All six are true, and words and Lean agree.

**B1.**
1. Not new in its main part. NEW.md says "not found", but the bound is the corpus's `Compactness.exists_sufficient_card_lt`; I derive `exists_enough_card` from it in `Nov1.lean`. Only the step about refusals is added.
2. The corpus's `run_cut` argument made general; a routine simulation argument. I found no general statement.
3. Immediate from `established_iff_withdrawals` and `established_iff_lt_leastFaults` (`Nov1.withstands'`). It is the erasure-distance condition, as B1 says.

**B2.**
1. Not found in the corpus. A direct instance of `list_of_pairs`; the usual pair-merging argument for synchronizing words.
2. Not stated in the corpus, but its hypotheses are the corpus's `Preserved` and `KWitnessed`, and the main direction follows from `exists_list_of_never_lost` in about 20 lines (`Nov2.gather'`).
3. A corollary of `settleable_iff_no_obstruction` plus a count (`Nov2.survives'`, 8 lines).

None is strong evidence of new reach. B2's first is the best.

## 4. Defects

- **B2 `heard`** is described as what a reading "is sure to tell apart". A situation with no outcome is told apart from everything, itself included, and a test that never gives an outcome meets every demand (`silent_tells_all`). ACCOUNT.md does not warn of this. B1 has the same gap in `Shows` and says so.
- **B2** claims 3, 5 and 18(a) as met without the required evidence.
- **B2 stage 1** gives "no" and "does not apply" the same demand (`no_and_na_same`); stage 2 can separate them.
- **B1** claims 18(c) as met, though the old definitions are present.
- **B1 `position_is_lost`** is correct but uses a question with no possible reply and an empty state; it is a boundary matter.
- I found no vacuous sample recovery and no hidden added hypothesis.

## 5. Exposure and limits

A listing command printed file names and sizes (not contents) of B3, B4 and B5. An index of the user's memory notes and a task list were in my context unasked; I opened no note. Corpus search was by text and by reading candidates, not exhaustive.

**Files:** `Solve`, `Cap1`, `Cap1b` (B1), `Cap2`, `Cap2b` (B2), `Nov1`, `Nov2`, `D1`, `D2`.
