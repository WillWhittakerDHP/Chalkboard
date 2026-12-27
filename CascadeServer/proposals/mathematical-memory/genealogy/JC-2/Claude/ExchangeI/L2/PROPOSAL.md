# When can no inquiry ever spoil a later question?

## Question

Tests report something and also change the situation they are applied to. We usually want to know about the situation we *started* in. When is it safe to ask in any order, without planning, never destroying the chance to answer something else?

## Primitive data

A system `M`: situations `S`, tests `T`, a report `rep t s`, a successor `nxt t s`. An inquiry is a finite-depth adaptive tree ending in an answer. A question is any relation `Q : S → A → Prop` ("x is acceptable in s"); it may accept several answers or none. It is posed on a promise `P ⊆ S` and always concerns the original situation. `Same a b` means no word of tests distinguishes `a` from `b`.

**Lossless:** if a test gives `a` and `b` the same report and sends them to `Same` situations, then `a` and `b` were already `Same`. This is a condition on one test and two situations at a time.

## Main results (Lean, proved, unless marked)

1. **No regret** (`lossless_iff_no_regret`). `M` is lossless iff, for every finite promise, every solvable question remains solvable after every adaptive inquiry whose reports were kept. The local condition is exactly the global one.
2. **Master word** (`Lossless.master`). In a lossless system any word already performed extends to one *fixed* word separating everything in a finite promise that could ever be separated. Adaptivity then buys no solvability.
3. **Class criterion** (`Lossless.solvable_iff`). There, a question is solvable iff each `Same`-class within `P` has a common acceptable answer. For single-valued questions, solvability on all pairs suffices (`Lossless.pairwise`).
4. **Conjunction** (`freeConj_iff_master`). In *any* system, on a finite promise, solvable questions are always jointly solvable iff one inquiry settles everything settleable.
5. **Undoable disturbance is free** (`lossless_of_injective`). If `S` is finite and each test acts injectively, the system is lossless.
6. **Retrodiction** (`lossless_iff_retrodict`). Lossless iff, given equal reports, "now indistinguishable" and "originally indistinguishable" coincide.
7. **No finite locality** (`oneShot_not_local`). For every n there are n+2 situations whose identity is solvable on every proper subset but not on the whole.
8. **Copies** (argued, not formalised). If identity is solvable on every k-subset of n situations (2 ≤ k ≤ n), then ⌈(n−1)/(k−1)⌉ fresh copies of the unknown situation suffice, and this is sharp. *Upper bound:* solving on a k-subset of the surviving candidates (padded if necessary) leaves at most one member of that subset. *Lower bound:* take one-shot tests, one per k-set K, reporting x if x ∈ K and otherwise a fixed k₀ ∈ K. An adversary always reporting k₀ eliminates at most k−1 candidates per copy.

## Maps

A map `M → N` sends situations forward, tests backward, and decodes reports, commuting with `rep` and `nxt`: `M` implements `N`. Maps compose. Inquiries pull back with the same answers, respecting sequencing and composition of maps (`eval_pull`, `pull_bind`, `pull_comp`). So solvability transports from `N` to `M`, and `Same` is pushed forward. Losslessness is **not** transported: deleting tests is a map, and it can destroy losslessness (`veil`: hiding is harmless only while showing remains available) or restore it (`kill`).

## Operations

| Operation | Law | Boundary |
|---|---|---|
| Conjunction | free on finite `P` iff a master inquiry exists; hence free if lossless | fails for `oneShot` |
| Alternatives | solving the left disjunct solves the disjunction | does not split: `half` is lossless and solves a disjunction with neither disjunct solvable |
| Restriction | solvability passes to smaller promises | does not glue from any bounded size (`oneShot`); from pairs if lossless and single-valued |
| Sequence | `eval_bind`: the second inquiry runs on the situation left behind; no regret iff lossless | infinite promises (`patience`) |
| Iteration | taking words as single tests preserves and reflects losslessness (`iter_lossless`) | finite words only; no unbounded search |

## Known mathematics

Situations and tests form a Mealy machine; initial-state identification goes back to Moore. Distinguishing and homing sequences, the n(n−1)/2 homing bound (Hibbard), validity of inputs (Lee–Yannakakis), and the fact that convergence-free machines have distinguishing sequences are known; I cite these from memory, unchecked. Results 2 and 5 are close to that theory. The departure begins with arbitrary questions with several acceptable answers on a promise, and the exact equivalences 1 and 4 between a local condition, order-freedom and conjunction. I did not search for prior statements of these.

## What it generates, what resists, what fails when weakened

It should generate order-freedom theorems, compositional reductions between experimental set-ups, and quantitative costs of loss (copies). What resists: chance reports, costs, and claims accepted and withdrawn on changing grounds; reports here are never retracted.

Weakening breaks things in definite places:

- *Lossless weakened to "a master inquiry exists"*: conjunction survives, regret returns (`kill`: looking tells all, but a silent kill comes first).
- *Finite `S` dropped in result 5*: false (`drift`).
- *Finite promise dropped in result 1*: false (`patience`, next).
- *Losslessness dropped in result 2*: an adaptive inquiry may identify everything while no fixed word does (`branch_adaptive`).

## A construction it cannot supply

Assume a lossless system and an infinite promise. There is in general no operation taking a solving inquiry and a completed test to a new solving inquiry. In `patience`, one reading answers the question "which bit?". Hiding the situation loses nothing, since every pair can still be separated, but the hidden bit appears only after a delay that no finite-depth inquiry can bound. Both halves are proved (`patience_lossless`, `patience_regret`). Pairwise recoverability is not uniform recoverability.

## Computation

`len.py` finds the shortest master word in systems with n pairwise distinguishable situations, two reports, and lossless tests. The largest value found was 1 (n=2, up to three tests, exhaustive) and 3 (n=3, up to two tests, exhaustive). In random samples it was 6 (n=4), 10 (n=5) and 13 (n=6). The first four equal n(n−1)/2; the n=6 sample falls short of 15.

## Prediction, not yet examined

The worst case n(n−1)/2 is already attained, for every n ≥ 2, by systems in which every test merely *permutes* situations and gives a two-valued report. Undoability would then remove regret but save no time. Refutation: one n for which every such permutation system, with any number of tests, has a shorter master word. n=4 is a finite check, since there are only 384 possible tests.

## Next problem

Result 8 concerns identity. Let `Q` allow several acceptable answers and be solvable on every k-subset of an n-element promise. If some `Same`-class has no common answer, no number of copies helps (three situations, no tests, pairwise but not jointly compatible answers). Otherwise n−1 copies suffice, since each copy can eliminate one class. So the least sufficient number c(n,k) satisfies ⌈(n−1)/(k−1)⌉ ≤ c(n,k) ≤ n−1 (argued). Determine it. The faster elimination breaks because an answer acceptable throughout a k-subset eliminates nobody. For k=2 the bounds meet; the first open case is c(4,3), which is 2 or 3.
