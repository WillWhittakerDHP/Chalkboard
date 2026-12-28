# L1: what the new results change in the corpus

**Net effect.** Little is replaced and nothing gets shorter overall. One module, ForgettingWords, should rest on MG2: better bounds, but about 135 more lines once the needed new material is counted. The rest of the corpus stands. On coarsest partitions and standing entries it already had much of MG1 and MG3, and in places says more. 100 declarations were judged: 91 keep, 9 other.

Line counts for "rests on" add up declarations only (no Mathlib, headers or blank lines).

## Tried and compiled (old proofs absent; axioms checked on the main new statements: only the usual three)

1. **ForgettingWords from `G2.forgetting`: replacement. Adopt.** Class theorem: n⁴ becomes n³/3. Word theorem: n³ becomes (n−1)(n²−2n+3)/3. Both old statements follow word for word (`OldStatements.lean`). Module 100 → 48 lines, 3 → 2 theorems. The two theorems together rest on 214 lines instead of 231, but 187 of those are new, and the old 122 in PresentQuestions stay for their own sake. Corpus net: about +135. The word theorem alone goes from 54 to 199 lines for a factor of 3. No users in the view. MG2 had to stop importing this module. The unused import of ResetWords and the text about it went.

2. **`exists_lasting_partIssue_length_le`, n⁴ → n³ by `G2.one_list_shorter`. Unresolved.** It compiles and all eight modules downstream recompile unchanged. But it rests on 670 lines instead of 160, and the old proof is still needed in part: the new theorem assumes a strategy, while the corpus derives one from pairs. After change 1 nothing present uses the length. Take it only if `one_list_shorter` enters for its own sake.

3. **Standing entries and verdicts: merge, checked both ways.** `Stands` is `Verdict (Acc …)` with the relation turned round. A new parent, `existsUnique_mem_iff`, gives both `existsUnique_stands` and `G3.wf_unique`; `G3.ring_iff` now follows from `exists_stands_cycle_iff` and gains the case n = 0. StandingEntries 115 → 119 lines, MG3 734 → 711. Worth doing only if MG3 enters.

4. **Coarsest partitions: merge, checked both ways.** Without symmetries `G1.Passes` is exactly `Sufficient`, and `single_valued` is equivalent to `isCoarsestSufficient_ker`. With symmetries they differ (`Merge.symmetric_differs`). `coarsest_iff` and `exists_coarsest_iff_sSup` share a one-line lattice fact. CoarsestPartitions 121 → 124, MG1 890 → 888: no saving. Keep the corpus. Its sharing criterion improves MG1 when there are no symmetries (`Merge.coarsest_iff_sharing`).

5. **Attempted removal of the lasting length bound. Do not remove.** Users: `exists_lasting_partIssue_iff_pairs` and `exists_forgetting_class_iff`. Both broke. The first was reproved in 3 lines without a length; the original ForgettingWords then failed and the edition's compiled. Eight other modules compiled. Lost: any length for lasting settlement, and n² for one pair.

6. **Addition: `exists_greatest_of_injective` with length C(n,2)**, from `G2.separate_sharp` (37-line file). The corpus states no length. Not put in place of the old theorem.

## What the corpus already had

- `G3.ring_iff`: wholly.
- `G3.wf_unique`: nearly (the case of objections). `definite_iff`, the converse over all sayings, is new. For one fixed relation well-foundedness is not necessary (`Merge.stands_unique_not_wf`).
- `G1.coarsest_iff`: nearly. `G1.single_valued`: wholly without symmetries.
- A strategy replaced by a list for a lasting question: `exists_lasting_iff`. New are one list for all questions and its length.
- `Successor.ForGood`, `forGood_down`, `forGood_after`, `G2.fut` repeat `lasting`, its laws and `Fut`.

Not replaced: `exists_settlesPresent_length_le` (n times the need of one state) is not comparable with the new cost.

## Counts

Judgement: 93 yes, 6 uncertain, 1 no. Disposition: 91 keep, 3 restate more generally, 2 derive, 2 unresolved, 1 merge, 1 retire (a private lemma). Evidence: 26 compiled, 73 argued, 1 untested.

Changes 1–4 together: the four corpus modules go from 935 to 891 lines, and need about 583 lines of new declarations.

## Not done

- The 187 lines were not extracted into a module of their own; the edition imports the new files whole.
- The sources of Acts, Lists and Tools are not in growlib, only compiled files, so their proofs were not read.
- Whether `exists_coarsest_iff` could go through the sharing criterion was not tried.
- Absent modules may use what is listed as unused; that includes `exists_forgetting_*` and StandingEntries. BookI.Families and Form.Ops are imported in the view but absent.
- 73 dispositions rest on reading alone.

## Exposure

`lines/L1` already held `Main.lean`, `PROPOSAL.md`, `rk.py`; not opened, not changed. Listing the scratch folder showed the names of the other folders under `lines/`; none was opened. A list of memory note titles came with the session; none was opened. No server, web or GitHub.

Files: `edition/src`, `edition/build`, `removal/`, `work/`.
