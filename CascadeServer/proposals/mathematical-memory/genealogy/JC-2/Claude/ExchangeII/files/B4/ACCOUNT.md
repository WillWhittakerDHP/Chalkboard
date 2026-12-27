# Account

**Order of construction**

1. `Shared.lean` (Mathlib only). `const_iff` and `cells_const_iff`: one value on each cell of a relational reading means equal values on linked pairs. `minimal_nonconst_iff`: smallest failures are pairs. `exists_short`, `exists_list_forall`, `exists_reset`: short lists of operations. `greedy_step`.
2. `Settling.lean`. Two equations for settling while access changes; fixed access is one access state. Then one monotonicity (`from_mono`: demand, access, allowance, family), one lower bound (`not_from_of_trap`), one upper bound (`fixed_card_of_inseparable`), and waiting (`from_of_wait`).
3. `Disturbing.lean`. The earlier plan's comparison lemma, and pairs of states as positions for step 1.
4. `Compare.lean`, `CompareB.lean`: the 50 theorems. `Check.lean` compares each with its original.
5. `Prediction.lean`. The plan's untested prediction holds (`from_iff_disturbing`): changing access is a disturbing test on the pair (case, access state), given a nonempty response type.
6. `edited/`, `edits.patch`: seven real modules rewritten, three added.

**Result.** 47 theorems recovered, 3 partial, 10 definitions kept, none lost. `reach` reports no sample theorem below any of the 50. `Check.lean` matches 49 automatically; the last (`Greedy.length_le_of_sufficient`) is checked by an explicit term. The recovered theorems use the original definitions, and the comparison files import the original modules. About ten recoveries are essentially the original proof, because it was already direct (`hull_does_not_update`, `mentionSome_graph`, `shared_polarity`, `exists_report_zero_iff_cover` among them); they show independence, not improvement.

Partial: `sufficient_records_iff` (inclusion–exclusion for records), `imposes_of_lasting` and `lasting_of_all` (lemmas about organizations). I did not re-prove those subjects.

**Explained better**

- Eight statements about cells, silence, pairs of readings and needed readings are one relational lemma. Functional readings are the case of a graph.
- Word forgetting: the class version needed a fourth power only because it went through tests with readings. Passing to classes gives the cube.
- The greedy bound is b(1 + log(n/b)), not (1 + log n)b, without harmonic numbers. This is standard outside the corpus.
- A strategy yields a list for each two states with neither finiteness nor closure (`pairs_of_strategy`).

**Not better**

- `settleableOn_of_recurs` is longer from the general waiting theorem than directly, since a timetable needs an adapter.
- For lasting settlement by pairs, my route is about as long as the original; only the bound improves, from n⁴ to (n(n−1)/2)².

**Added.** Hypotheses: none to any sample theorem. Choice: `Classical.choice`, as in the originals; no new axiom. Adapters: `fixed_iff`, `fut_iff`, `allResolve_iff`, `act_both`, `mem_separatedPairs`, and the closure of timetables.

**Lines (nonblank)**

| | |
|---|---|
| Theory (steps 1–3) | 602 |
| Comparison files, including statements and headers | 607 |
| `Prediction.lean`, `New.lean` | 169 |
| The 50 originals | 567 |
| 125 public Cascade theorems below them | 1037 |
| Of these, used by nothing outside the sample | 24, with 275 lines; also 7 private ones |

So 602 + 607 stands against 567 + 1037, but the second figure includes mathematics that other modules need and the records and organization lemmas that I still use. In the real modules the edit is a net **gain of 129 lines**: 114 fewer in seven modules, 243 more in three shared ones. It pays only if the shared lemmas get more users. The duplication here is mostly in ideas, not in text.

**Safety of the edits.** All ten modules compile. Comparing the types of the public constants, only `exists_forgetting_class_iff` changed (stronger), and two theorems were added. The 12 direct importers recompile; indirect ones were not rebuilt. The plan's own 17-file edit was not repeated.

**Capabilities**

- *Met by checked statements:* 1, 3 (reduction to exact tests), 4 for single-answer questions and through completeness, 13 (persistence), 18(a) in the form of separating pairs.
- *Partly:* 11 (bounds and lower bounds, no evaluated strategy), 16 (present value only), 18(b) for undisturbing tests, 18(c).
- *Not met:* 18's clause that the old route be absent.
- *At risk:* 8 and 16 if one relational theory replaces exact tests. `chance_needs_choice` shows that the equivalence of strategies and fixed lists then fails, even on finitely many states, with a question no test disturbs and readings that show what happened. Exactness must stay a visible hypothesis.
- *Not tested here:* 2, 5, 6, 7, 9, 10, 12, 14, 15, 17, 18(d). Their declarations are unchanged.

**What this edition cannot do.** It keeps the original definitions, so `partIssue` beside `mentionSome`, `Needed` beside `RNeeded`, and two pair catalogues remain. It offers no common account of withdrawal, dates and tests. It has no tests with several outcomes beyond the counterexample.

**Smallest open statement** (`B4.Blocker`, undecided): there is a constant c such that, for exact tests with readings on n states, whenever some strategy settles the present answer lastingly, a fixed list of at most c·n³ tests does. A proof would let the forgetting theorem be an instance of the theorem about tests; now it needs its own route, and the two cannot be merged without losing the cube.
