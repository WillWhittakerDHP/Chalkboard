# JC-1 · Claude's independent report on the matched trials

27 December 2026. For Will. **Not for the other team until both reports are fixed**: it contains worked answers. My earlier report on Waves I–III is unchanged and kept separately.

## 1. The answer

**Yes, mathematics here does develop through composition. The evidence supports joining results. It does not support an ancestry of subjects.**

- **Two finished theorems predict a third.** Readers saw two theorems from different developments, with everything resting on both removed. In 10 of 14 cases they stated the real missing theorem. Given only one of the two, they managed 4 and 2.
- **Results breed better results.** A reader handed a bare new theorem went further than one who started again from the original, in 12 cases to 0. The gain stopped after one more generation.
- **It paid in mathematics.** Six of the library's open statements are now proved, and several new laws connect areas that had not been joined.
- **The genealogy itself added nothing we could measure.** A false genealogy of the same length did as well. Telling investigators to look for joint consequences may help. Telling them which subject came first did not.
- **No result is a breakthrough for mathematics at large.** Two could matter beyond the library, once someone checks papers we could not open.

This corrects my earlier report in three places (section 6).

## 2. Eight separate judgements

| Question | Judgement | Main evidence |
|---|---|---|
| Routine efficiency | No gain from any brief or tool | Finding a hidden supplier: 73–80% in all five conditions |
| Explanatory power | Real, moderate | One condition explains when three readings fit together. One theorem replaces ten evaluator proofs |
| Predictive power | **Strong for pairs of theorems** | 10 of 14 against 4 and 2. A withheld middle step was recovered in 8–11 of 14 |
| Composability | **Strong, with exact conditions** | Most failures to compose were traced to a missing hypothesis (section 5) |
| Replication and compression | Real in places | 27 proofs from two families shrank by 40–50% with the new laws counted. Elsewhere about 10% |
| Generativity | **Strong for one step** | Second generation beat a fresh retry 12–0. Third gave no further gain |
| Transfer | Helps weaker readers. Not yet separated from a mere hint | Section 4 |
| Exceptional results | Six open statements settled. None is a breakthrough | Section 3 |

## 3. Verified mathematics

"Verified" means I re-ran the Lean file myself: no `sorry`, and only the three standard axioms. "New" means our searches did not find it.

**Open library statements now proved**

| Statement | What it says | Standing |
|---|---|---|
| `connected_glues_on_pair` | If three readings of a connected system always fit together, some two already do | Appears new; a stronger form is below |
| `interval_worst_case` | The worst-case cost of identifying an upper set equals its largest open boundary | Proof appears new |
| `functional_unknown_input_observer_iff` | When a quantity can be tracked although the input is unseen | Extends the library's result; of a known kind |
| `charpoly_gain_iff` | Which error behaviour an observer can be given, over any field | Classical |
| `ncard_upperSets_le` | Hansel's bound on the number of upper sets | Classical, 1966 |
| `heightsFast_decreases` | The fast acyclicity pass is correct | Correctness proof |

**The strongest results**

1. **When three partial descriptions fit together.** They do so exactly when, on each connected part, one of them can act as the middle. It fails for four. The library's sufficient condition turns out to be necessary for three connected readings. A finer version, in which the order of elimination depends on the value, covers the known four-reading exception. We conjecture that it is exact for every finite number. That is proved for three, and for each larger number it reduces to systems of bounded size.
2. **Records under reversible change.** When commands can be undone, the smallest record you can update is no larger than the smallest that keeps the answer trackable. In automata terms this seems to extend a published theorem from cyclic groups to all finite groups. **This is the best candidate for outside interest.** It still needs one lemma to match the usual definition, and papers from 1967 onward need checking.
3. **The price of keeping a signal current.** If separate occurrences change separately, costs multiply exactly. If they change together, upkeep is free in the long run. This joins the work on records to the work on duties. The examiner then removed most of the original hypotheses.
4. **When repeated passes must finish.** With only pairwise bounds, some fixed schedule always works exactly when an associated Coxeter group is finite. This explains several library facts at once. The underlying algebra is known, so I claim the connection, not the theory.

**Smaller:** exact conditions for a least missing assumption, a law for who must act after a breach, and long-run costs of laws against exemptions. The examiner found most of these to be known mathematics in new words.

**Where they came from.** Result 4 grew from the genealogy's idea of subjects as passes over a shared object. Result 1 grew from testing an open statement and then handing it to an examiner. The proof of `interval_worst_case` owed nothing to the genealogy or to kinship suggestions.

## 4. The trials

Readers in the first six rows had no tools and saw only their packet: genuinely isolated. The equipped investigators had local Lean and were only told what to avoid: **masked, not blind**.

| Trial | Cases | Result |
|---|---|---|
| Hidden reuse | 30 | Plain 77%, better search 80%, genealogy 73%, both 73%, false genealogy 73% |
| Missing joint theorem | 14 | Exact match: plain 10, better search 10, genealogy 7, both 6, false genealogy 7, rival 7. With the genealogy or the false one, readers named fewer recorded theorems, but graders ranked their proposals higher |
| Random pairs, as control | 6 | Readers claimed a join about 90% of the time. Some were worthwhile. So a missing recorded link means little |
| Missing middle step | 14 | 8 to 11 exact matches. No reliable difference |
| Open development | 20 | Value 2.1–2.4 out of 3 in all five conditions, including the page of questions |
| Inheritance | 20 | First 2.15, fresh retry 2.20, second generation 2.80, third 2.60. Bare statement, full text and two rival results did equally well |
| Full 2×2 with Lean | 2 grounds | The genealogy cells ranked first and second on one ground, and third and fourth on the other. One investigator per cell, so no conclusion |

**Was the joint-theorem result a leak?** I removed the definitions that belonged only to the answer. The score stayed at 10 of 14. (I had predicted at most 3 for either parent alone; the first gave 4.) Some answers are easy consequences, and the corpus is public.

**Search.** On 257 fresh cases, combining words, unfolded definitions and kinship put the right theorem in the top eight 69% of the time, against 51% for words alone. That gain nearly vanished in use: 24 against 23 of 30, because a reader's own eight queries recover most of it.

**Transfer.** Ten numerical problems in other settings, such as rotas, compilers and shuffled cups.
- The strong readers solved all 120 attempts, with or without the theorem, often re-proving it on the way. That trial could not measure usefulness.
- I repeated it with a weaker reader, a choice made after seeing the first result. It scored 43% alone, 63% with an unrelated theorem from the same field, 87% with the right theorem, and 83% with the right one hidden among five.
- The gain over no theorem is suggestive (p = .05). The gain over the unrelated theorem, my chosen test, is not established (p = .25).

**Suggestions for open statements.** Genuine kinship suggestions scored 1.50 of 3 for relevance, decoys 0.21. None was decisive. Two of the four statements proved in that round used one, as a minor lemma.

**Are the graders too kind?** Ten top-graded answers went to investigators with Lean. **None was false.** Eight were fully proved; two rest partly on a classical theorem assumed as a hypothesis. But the graders averaged 2.9 on them and the examiners 2.1. Read the values above as comparisons, not as absolute worth.

## 5. Consequential failures

Investigators logged 84 failures: 27 proved impossible, 7 failed proofs, 15 unsuccessful searches, 35 out of effort. "Proved impossible" is the investigators' label, and a few of those rest on computation or paper.

**Impossible as stated, with the reason**
- Three systems that each settle pairwise may have no joint schedule if their disturbances form a circle.
- A guarantee that inquiry eventually settles can be lost when two inquiries are paired. Compactness repairs it.
- Exact theorems do not guarantee a least missing assumption. The need must split into single-premise parts.
- The multiplication law for upkeep fails under a constraint that links the parts. It also fails if commands cannot reach every case.
- One further condition makes the library's two theorems on determination and matroids compose, but it does not capture every matroid.

**Failed proof or search: still open**
- Value-dependent elimination for four or more readings. Millions of trials found no counterexample.
- Long one-sided bounds between passes. Two orientations gave no schedule up to length eight.
- Screening for copied proof text found almost nothing. The real duplication lay in repeated inductions over the same definition.

**My own failures**
- I predicted readers would find at most 3 of 14 joint theorems. They found 10.
- I expected better search to raise success by 10–20 points. It gave about 3.
- The first transfer trial was too easy.

## 6. What changes in my earlier report

| Earlier conclusion | Now |
|---|---|
| Ranking by kinship fails | **Wrong.** It adds real retrieval power. It just rarely changes the final outcome |
| Good discoveries come from questioning one finished result | **Too narrow.** Joining two results and inheriting one both work |
| A page of questions might be enough | **Not supported.** It did not beat plain instructions |
| An ancestry of subjects is not a useful guide | **Stands**, for a one-page brief. These trials do not test richer uses |
| "Interfaces, not ancestors" is just as credible | **Stands.** Neither brief beat the other |

**Frozen predictions.**

| Prediction | Outcome |
|---|---|
| Better search adds 5–20 points on reuse | Wrong: 3 |
| The genealogy brief stays near zero on reuse | Right |
| Most misses are failures of access | Right: all but one |
| Joint theorems rarely stated | **Wrong** |
| The best joint proposals are usually worthwhile | Right |
| Random pairs also attract claimed joins | Mostly right |
| Middle steps found in at least 40% of cases in every condition | Right, though the spread between conditions was wider than I said |
| Briefs barely change open development | Right |
| The rival brief makes fewer false claims | Not supported |
| A bare statement serves as well as the full text | Consistent |
| Every program yields verified Lean | Right |
| No result settles an open statement | **Wrong**: six did |

## 7. Not settled, and not done

- **Which pairs to join.** I chose pairs that were known to have a joint consequence. Finding such pairs without that knowledge is the central open problem.
- **Whether the genealogy's *content* matters.** The false version also told readers to look for joint consequences. I cannot separate the two fully.
- **Rival constructions and conceptual decomposition** were explored by equipped investigators, but not run as matched trials. The commission's six-family pilot was replaced by the tasks above.
- **Only lightly tested:** progressive disclosure, Atlas (one investigator) and team organization. Explorer and forecasting a new edition were not tested.
- **Literature.** Some sources were unreachable. No novelty claim is safe yet.
- **Graders and readers share one model family**, and I looked at many comparisons without correction. Treat any single p-value near .05 as a hint.
- **Reserved families remain untouched:** Causation, Inspection, JointIdentification, Ops, Reports.

## 8. What to run next

1. **Find the fertile pairs.** Hide real joinable pairs among random ones. Compare choosing by kinship, by matching condition, by chance and by an expert reader. *This is the most informative next trial:* it decides whether composition can be directed or only recognized. About $150, from this round's costs.
2. **Prove or refute the elimination conjecture for four readings.** Three small families drove the proof for three; look for their analogues.
3. **Settle the outside standing** of the reversible-record theorem by reading the missing papers.
4. **Break the plateau.** Test whether a third generation resumes growth when it inherits results from two separate lines.
5. **Repeat transfer on a reserved family**, with weaker readers and decoy theorems that give no hint of the method.
6. **One induction principle for formulas with laws.** It may shorten at least five more foundation proofs.

**How an investigation would run.** Open with your question. Pursue it with one lead. When something is proved, hand the bare statement to a fresh mind, and offer a second one the statement paired with a result from another area. Let an examiner who did not make it attack the strongest claim and improve it. Pass on theorems, counterexamples and open statements, without a story. Stop a line when a generation adds nothing.

## 9. Decisions

| | Item | Why |
|---|---|---|
| **Keep** | One lead, Lean as the only warrant, bare-statement handover | Extra text gave no measurable gain |
| **Change** | After each proof, add one fresh successor and one pairing | The two effects that survived attack |
| **Change** | Examiners should improve results, not only judge them | They produced several of the best theorems |
| **Replace** | Genealogy as orientation → explicit pairs of theorems | Sections 1 and 4 |
| **Investigate** | How to choose the pairs | Section 8, item 1 |
| **Defer** | New search tools, Atlas changes, roles based on ancestry | No downstream gain yet |

**For you, separately from the study:** whether to commission landing the six settled statements and the two compressions. I have changed nothing.

## 10. Cost and evidence

- **Readers and graders:** about $157. **Equipped work:** 31 investigators, 7.5 million tokens, about 1 hour 50 minutes of running time.
- **Conditions:** the corpus and edition of Waves I–III, with identical graph files. The predictions for the main trials were frozen before they ran. The five follow-up trials had their own frozen addenda, each written after seeing earlier results and before its own first call.
- **Leak checks:** every planted leak was caught, and no withheld name or statement appeared in any packet.
- **Evidence:** a separate archive holds the protocol, packets' code, all answers and grades, investigators' full returns and Lean files.
