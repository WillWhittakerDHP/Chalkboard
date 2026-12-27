# The spectrum of inquiry

## The far theorem

**Spectral Theorem of Inquiry (conjectural).** Finite inquiries, including those whose tests disturb the situation, form a commutative semiring under *alternatives* (+) and *independent conjunction* (×), preordered by "can be answered through". There is an explicitly described compact space Σ of numerical invariants such that for all inquiries I, J: many independent copies of I can be answered through equally many copies of J, with a subexponential number of extra distinctions, **iff** φ(I) ≤ φ(J) for every φ in Σ. Every impossibility of large-scale inquiry then has a named numerical reason, and the list of reasons is known.

## The chain backwards, and where each link could fail

1. *Σ is explicit.* May fail: Σ may have no usable description. The analogous graph problem is open.
2. *Disturbing instruments join the semiring without changing the order among questions*, so invariants extend. May fail: interleaved access might make reductions between instruments badly behaved under +.
3. *Duality for questions.* Strassen's theorem (1988) gives it for any commutative semiring whose preorder respects + and ×, orders numerals as usual, and is Archimedean. Its hypotheses are proved here as separate laws. Applying the theorem is **argued**: neither the theorem nor the quotient semiring is in the file.
4. *Σ is not trivial, and sees more than pairwise conflict.* Proved.
5. **Earliest missing construction:** the preordered semiring of questions, with one computed point of Σ. Proved.

## Primitive data and maps

A **question**: finite situations S, finite answers A, a relation "a is acceptable in s", at least one acceptable answer everywhere. A **reduction** I ≼ J sends situations of I to situations of J so that each acceptable J-answer decodes to an I-answer without knowing the situation. Reductions preserve joint answerability backwards and compose. `num n` means "which of n?".

An **instrument**: states, tests, a report and a next state for each test. A **plan** is an adaptive tree with answers at its leaves; its requirement refers to the initial situation.

| Operation | Law or boundary |
|---|---|
| Independent conjunction | monotone, commutative, associative, unital, distributive; cost multiplies |
| Alternatives | monotone, commutative, associative; cost adds |
| Restriction | never harder (`pull_red`), so never dearer |
| Conjunction on the *same* situation | asking twice equals asking once (`same_twice`), so cost does not multiply |
| Sequence | without disturbance, separately solvable implies jointly solvable; with disturbance this fails |
| Iteration | k independent copies: cost^k, and the per-copy number of answers converges to cost |

## Main results (all proved in `Main.lean` unless marked)

**A. Cost.** `cost I` is the least total weight on answers giving every situation acceptable weight at least 1. It is monotone, additive, multiplicative and equals n on `num n` (`cost_spectral`). Multiplicativity is proved from the covering side alone, by averaging, without linear-programming duality.

**B. Asymptotic price** (`rank_limit`). If rank(I) is the fewest answers that suffice, then rank(Iᵏ)^(1/k) → cost I.

**C. Maximality** (`cost_greatest`). Every invariant with the four properties in A is at most `cost`.

**D. Arity invariants** (`costAt_spectral`, `costAt_injective`). Forget every obstruction needing more than r situations, then take cost. For each r ≥ 2 this is again a point of Σ, and these points are pairwise different. At r = 1 additivity breaks (`costAt_one_fails`).

**E. Arity hierarchy** (`hollow_hierarchy`). In H_n there are n+2 situations and answer a is acceptable everywhere except at a: any n+1 situations share an answer, all n+2 do not. Then H_m ≼ (H_n)ᵏ for some k **iff** n ≤ m. No quantity of wide obstruction replaces a narrower one.

**F. The triangle** (`triangle`). H_1 has cost 3/2, yet no number of copies yields two distinguishable situations. *Computed* (`rk.py`): one to four copies need 2, 3, 5, 8 answers.

**G. Instruments.** Two instruments on independent situations jointly solve a conjunction iff each solves its part alone, whatever the interleaving and disturbance (`solves_par`). An explicit three-state instrument solves two questions separately but not jointly; two copies of the situation repair this (`probe_not_both`, `probe_two_copies`).

*Argued:* costAt r I = cost I once r ≥ |S|, so on each question the invariants stabilise at the maximum.

## Known mathematics, and the departure

`cost` is the fractional covering number. B is the Lovász greedy bound with the classical product theorem for hypergraph covers (McEliece–Posner, Lovász). The spectral framework is Strassen's; Zuiddam applied it to graphs, which here are the questions determined by pairwise conflict. On those every costAt r agrees (argued). The departure is D and E: obstruction arity gives infinitely many invariants on general questions, and a strict hierarchy under unlimited supply. I do not know these from the literature and have not searched it.

## What it should generate, what resists, what fails when weakened

*Generates:* impossibility proofs by evaluating one number; prices for bulk inquiry; separations of questions with identical pairwise behaviour.

*Resists:* acceptance and withdrawal of claims. An answer acceptable on all live situations stays so when situations are excluded; withdrawal needs situations to return or change, and a question has no record of grounds. Dependent sequence, where the second question depends on the first answer, also has no operation here.

*When weakened:* drop "the answer must say which alternative" and additivity goes. Use r = 1 and D fails. Let the two situations in a conjunction be correlated and multiplicativity fails (`same_twice`). Drop totality and cost is undefined.

## A construction it cannot supply

A single question standing for a disturbing instrument. For the three-state instrument, no question it solves has answers that decode to answers for everything it solves (`probe_no_strongest`). An instrument is a menu of questions, not a question, so link 2 needs a new object. Without disturbance the obstacle goes for any finite list of questions, by `solves_and_of_still`.

## Prediction, not examined

There is an invariant φ in Σ with 1 < φ(H_1) < 3/2: a genuinely ternary quantity between "invisible to pairs" and "full cost", as Lovász's theta sits between capacity and cover for graphs.

*Refutation:* any k with (5·H_1)ᵏ ≼ (2·H_1² + 3)ᵏ. Every φ would then satisfy 5x ≤ 2x² + 3 at x = φ(H_1), that is (x−1)(2x−3) ≥ 0, which excludes the interval. Conversely, if such a φ exists, no k works. For k = 1 no reduction exists (argued): any two points of H_1² share an answer, so each copy of H_1² can serve only one of the five triangles; the remaining three triangles would need at least two of the three single points each.

## Next problem

Define reduction between instruments: a plan-level simulation in which each test of M is carried out by a plan on N. Decide whether it respects alternatives and independent conjunction, and whether, for questions regarded as one-use instruments with unpredictable acceptable answers, it agrees with ≼. If it does, prove that every costAt r extends to instruments and compute the extension on the three-state instrument. If not, exhibit two questions that become comparable only through disturbance.
