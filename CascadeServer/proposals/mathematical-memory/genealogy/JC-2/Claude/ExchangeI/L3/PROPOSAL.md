# The shape of resolvable ignorance

## Question
A machine can be used once, and looking at it may spoil it. For which sets K of hypotheses is there one adaptive strategy that names the true hypothesis, whichever member of K it is? Call K *resolvable* and let Δ be the family of all resolvable sets. **Which families Δ occur, for which kinds of machine, and what does the shape of Δ reveal about the machine?**

## Primitive data
- **Machine on H:** states, tests, reports, `init : H → State`, `out`, `next`. A hypothesis fixes the initial state completely, and tests may change the state.
- **Strategy:** a finite-depth tree with arbitrary branching. It may return "no verdict".
- **Realizable family:** Δ is exactly the resolvable sets of some machine.
- **Maps:** an injection i : G → H of hypothesis sets pulls Δ back to `pull i Δ`. This preserves realizability and composes contravariantly (`pull_comp`). Merging hypotheses is not a map here, because it changes the question.

## Main results
All are proved in `Main.lean`, with standard axioms only, unless marked.

1. **Representation** (`realizable_iff`). Δ is realizable iff it is nonempty and every K ∈ Δ has a colouring f of H, injective on K, such that every set on which f is injective lies in Δ. So realizable families are the unions of partial-transversal families of partitions. Adaptivity and depth add nothing to the *shape* of Δ.
2. **Exchange** (`Realizable.exchange`). If K is resolvable and s is new, then K+s is resolvable, or K−k+s is for some k ∈ K.
3. **Matroids occur** (`matroid_realizable`). The independent sets of every loopless finitary matroid, infinite ones included, form a realizable family.
4. **Matroids characterized** (`hereditary_iff_matroid`). For finite H and nonempty down-closed Δ: Δ is the independence family of a matroid iff *every link* of Δ is realizable. The link of L is what can still be resolved beside standing hypotheses L.
5. **No bounded test** (`no_bounded_test`). For each N there is a finite, down-closed, non-realizable Δ, with members of size at most 3, whose restriction to any N or fewer hypotheses is realizable. The witnesses `Chain m` (m ≥ 3) are minimal: deleting any one hypothesis restores realizability. So there are infinitely many minimal obstructions, already at rank 3, and no finite list of forbidden subfamilies.
6. **Exchange is not sufficient** (`exchange_not_sufficient`). *Computed:* on at most 4 points exchange suffices. On 5 points exactly one family up to isomorphism satisfies exchange and is not realizable: the five-vertex Möbius band 012, 013, 024, 134, 234.
7. **Two boundary regimes.** If tests never disturb, a finite K is resolvable as soon as all its pairs are (`undisturbing_pairs`). If reports and moves are nondeterministic, every down-closed family containing the singletons occurs (`nondeterministic_universal`).

## Operations
| Operation | Status |
|---|---|
| Alternatives (choose a machine) | Law: realizable families are closed under union |
| Restriction | Law: closed under injective pullback |
| Conjunction (resolvable by *each* of two machines) | Boundary: fails on three hypotheses (`inter_not_realizable`). *Argued:* finite intersections of realizable families give every finite down-closed family containing the singletons, since each is an intersection of one-circuit matroids |
| Sequence | Law: `run_bind`; the second strategy starts from the state the first left |
| Iteration | Undisturbed: pairs decide everything. Disturbed: every proper subset can be resolvable while the whole is not (`realizable_proper`) |

## Known mathematics and the departure
Result 1 is related to adaptive distinguishing sequences (Moore; Lee–Yannakakis). Result 3 uses the partition of a matroid along a flag of flats, close to known reductions of matroids to partition matroids. In result 4 the final step is the known local augmentation axiom (|I∖J| = 1, |J∖I| = 2). I recalled these sources and did not check them. The departure is to classify machines by the whole family Δ, to characterize matroids by realizable links, and to exhibit the infinite set of obstructions. I have not searched for prior occurrences.

## What the foundation generates, resists and loses
- **Generates:** matroids, and unions of matroids that are not matroids.
- **Resists:** an edge plus an isolated point, the Möbius band, and the chains.
- **Weakening:** without determinism, exchange fails. Without disturbance, only single-partition behaviour survives. Without finite K, the pairs theorem fails (*argued:* identify an infinite bit string by reading bits; pairs are resolvable, but a finite-depth strategy has finitely many verdicts).

**Consequence.** A failure of exchange certifies that no deterministic machine with these hypotheses as complete initial states gives the observed Δ. Something is hidden or random.

## A construction it cannot supply
Assume complete hypotheses and determinism. Then there is no operation taking two machines to one whose resolvable sets are exactly those both resolve. The separating model has hypotheses 0, 1, 2 and partitions {02|1} and {0|12}. The joint family has {0,1} and {2} but neither {0,2} nor {1,2}. A nondeterministic machine does realize it.

## Prediction
A refuted first guess: pure realizable families of rank 3 have no first homology. Two partitions of five points already give a one-dimensional class.

Revised: **if all maximal members of a finite realizable family have size r, its reduced homology vanishes in every dimension ≤ r−3**, one dimension weaker than for matroids. *Computed* over F₂ with no exception for r = 3, 4: pairs of partitions on up to 7 points (one case truncated) and 6,000 random unions on up to 9. For r = 3 this says only that Δ is connected. **Not examined: r ≥ 5.** One union of five-part partition families with nonzero homology in dimension 1 or 2 refutes it.

## Next problem
Input: a finite down-closed Δ whose members have size at most 3, given by its maximal members. **Decide whether Δ is realizable. Is this NP-complete, or in P?** For one fixed K it asks for a 3-colouring, fixed on K, with no three-coloured non-member. That is a no-rainbow colouring problem, and result 5 encodes unbounded propagation of equalities in it. The first step is to build a clause gadget whose *other* maximal members stay realizable, as `chain_delete_realizable` does for the chain.

Then, in order:
1. Minimum number of tests, and minimum depth with binary reports, for a given Δ.
2. Questions coarser than identification.
3. Machines with some reversible tests, between results 5 and 7.
4. The homology prediction and its equality cases.

## Who else could use the answer
- **Constraint satisfaction:** no-rainbow colouring where every member must be covered simultaneously.
- **Evidence consumed by testing** (forensic samples, one-shot audits, interviews that alert the subject): Δ states which sets of suspicions one procedure can settle, and exchange prices the admission of a new one.
- **Quantum state discrimination:** unambiguous discrimination of pure states is governed by linear independence, a matroid condition. Result 3 gives a classical disturbing machine with the same family. This is an analogy, since the quantum task allows inconclusive outcomes.
