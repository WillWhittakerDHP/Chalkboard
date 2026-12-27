# Verifier V2: editions B3, B4, B5

**Method.** `Reach*.lean` lists, for each of the 50, the edition's own theorems its proof reaches. I then read all proofs. A recovery is *essential* if it runs through a general lemma of the edition with content of its own; *weak* if it reaches only the pair lemma ("a common answer iff every two agree"), an unfolding adapter, or a lemma repeating the original argument; otherwise *direct*. The line between the first two is a judgement (allow ±3). Six checked by fixed rule (every eighth theorem from the 7th in sample order): `mem_lasting_partIssue_iff`, `graph_obsBase_iff`, `exists_lasting_partIssue_iff_pairs`, `graph_obs_eq_pair`, `resolves_iff_hits`, `not_preserved`.

| | essential | weak | direct | the six |
|---|---|---|---|---|
| B3 | 17 | 21 | 12 | E E E E E W |
| B4 | 18 | 18 | 14 | W E E E E D |
| B5 | 14 | 23 | 13 | E E E E D W |

**No edition has one beginning that does the work.** Each has three nearly separate tools: pairs and smallest failures; a reach predicate on positions; short lists for pairs of states.
- B3: only 5 of its 17 use premises (`fam`) in the essential step. `Can`, `Parted` and `exists_list_parted` never mention them. `record_iff`, the premise form of disturbance, serves no recovery.
- B5: `exists_settlesPresent_iff_wins`, its link between rounds and acting tests, serves no recovery. `B5Acting` does not use `Win`. `resolves_iff_hits` and `perResponse_eq_obstruction` are direct.
- B3's `Can`, B5's `Win` and B4's `from_succ` are the corpus's `within` (`Settling/Obstructions/SettlingAsReach`).

**Capabilities.** M met, P partly, – absent.

| | B3 | B4 | B5 |
|---|---|---|---|
| 1 | P | P | P |
| 2 | – | – | – |
| 3 | P | P | P |
| 4 | M | P | M |
| 5 | P (three responses, two asked) | – | M |
| 6, 7 | M | – | M |
| 8 | – | **M** (`chance_needs_choice`) | – |
| 9, 10 | – | – | – |
| 11 | P | P | P |
| 12, 15 | – | – | – |
| 13 | P | P | P |
| 14 | P | – | – |
| 16 | P | P | P |
| 17, 18(d) (contestable) | – | – | – |
| 18(a) | P | P | P (one answer only) |
| 18(b) | P | P | M |
| 18(c) required | P | P | P |
| 19 | – | P | – |
| 20 | – | – | – |

Item 1 lacks only the case of no responses. 18(c) is proved everywhere, but on the original definitions; B4 also rests on corpus lemmas.

**Supplied** (`SupplyB3/B4/B5.lean`, `OriginalB5.lean`; no sorry, standard axioms).
- 12, easy in all: fuelled search, soundness, a sufficient fuel, evaluated.
- 15, easy in all: present family determines the effect of past information iff that information is a union of fibres.
- 16, example easy in all. Strategy criterion: about 25 lines in B5, using its otherwise unused bridge. B3 and B4 have no such bridge for acting tests; not supplied.
- 19: easy. In B5 an instance of `Win.sim`; in B4 from `Outcome`.
- 20: B4 immediate (`answer`). B3 needs a six-line evaluator. B5 needs a new procedure type: the one real gap.
- Also 8 (B3, B5), 9 and 18(a) for overlapping answers (B5), 11 (B3, B4), 10 and part of 14 (B3).

Because these were mostly easy and nearly the same text in each edition, they do not discriminate, except that B5 lacks procedures and B3 and B4 lack the bridge.

**New consequences.** All nine are true; differences follow.
- B3.1: matches. Strongest of the shared result; not in corpus. Shares its idea with B4.1 and B5.1.
- B3.2: matches. Minimum distance, extended to adaptive records. Not found in corpus..
- B3.3: **immediate corollary of the corpus** (`Known.b3_3`: `Greedy.length_le`, already for arbitrary covers, with `sufficient_iff_hits`). NEW.md says `Greedy` is only for one right answer; misleading.
- B4.1: a cube (n³) follows from the corpus theorem on states by passing to classes (`Known.b4_1`). Only the constant is new. Special case of B3.1.
- B4.2: Lean omits "at most three" and that every experiment has an outcome. Both hold (`plan_three`, `chance_total`). Not found in corpus; familiar from planning under nondeterminism.
- B4.3: matches if "can be made available" means whatever the readings say. Modest generalization of `settleableOn_of_recurs`.
- B5.1: matches; weaker bound than B3.1.
- B5.2: two corpus theorems (`Known.b5_2`); the edition says "short corollary".
- B5.3: matches. Ports `InclusionExclusion` (`alt`=`parity`, `marg_alt`=`record_parity_eq_zero`) to rational functions. Standard Möbius inversion.

**Defects.**
- B4: `SettlesNow` holds vacuously for tests without outcomes (`settles_nothing_happens`); totality must be a hypothesis.
- B4: `New.lean` "2" is a greedy bound, not NEW.md's 2.
- B4: its "undecided" `Blocker` is true: `Blocker.lean` proves it from B5 with c = 1.
- B5: `Win` is only a proposition; "settled" gives no runnable object.
- No inconsistent hypotheses found.

**Exposure.** None to other editions beyond the three assigned, or to research servers. An index of the user's memory notes was in my context at start; not opened or used.

**Not done.** 2, 13's characterization, 17, 18(d), dependence in 14 beyond a toy, 18(c) without old definitions. Corpus search was by text and module headers.
