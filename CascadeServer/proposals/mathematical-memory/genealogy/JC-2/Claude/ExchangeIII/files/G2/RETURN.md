# G2: what the undecided states leave no room for

`Main.lean` compiles in about 10 s: no sorry, no new axiom, no native_decide (`perm_sharp` uses kernel `decide`). Axioms: propext, Classical.choice, Quot.sound. `n` = states, `m` = least size of an image.

## Strongest result

**The first theorem with a shorter list, for every system** (`one_list_shorter`, `cost_le`). One list settles for good everything a strategy can, of length at most

    sum_{k=m+1..n} (C(n,2) - C(k,2) + 1)  +  (m-1)(n-m) + C(m,2)

This is never more than the old bound. For permutations it is C(n,2) instead of (n-1)^2 (`one_list_perm`), and C(n,2) is attained: proved for n=4 (`perm_sharp`: six operations, five never suffice), found by search for n=3, 5, 6. If lists lose at most two states, the bound is at most (n-1)^2 (`cost_square`), so the pattern seen in the searches is proved there.

## The chain

**1. One operation at a time** (`merge_later`). Call operations *postponable* if what f does after e could have been done before e by some list: f(e x) = e(u x). Commuting operations and permutations both qualify (`later_of_comm`, `later_of_perm`). Then n-m operations do all the merging, and what is left is closed.

*Branch* (`blind`, `blind_iff`). A list in which every operation occurs n-1 times has finished merging, in any order and without knowing the effects. For commuting systems these are exactly the lists that always work. Without postponability no count is enough (`counts_fail`, three states, two operations).

**2. Telling apart** (`near`, `one_list_later`). Because the rest is closed and never merges, classes already told apart occupy separate states. With r classes told apart, some undecided pair is told apart within r operations. Total for postponable operations: (n-m) + C(m,2). It uses `merge_later`.

**3. Back to the start** (`one_list_shorter`). The counting of 2 allows for the n-m states outside the image (`separate_sharp`). The same idea applies to merging: a shortest merging passes only through pairs that are not both left (`merge_near`).

**4a. Another subject: State** (`CascadeMemory/State/Observation/ForgettingWords.lean`). This uses the merging half of 3 on the quotient by future behaviour. In the corpus's own `after`:
- `exists_forgetting_class_iff` had the fourth power n^4. Now 3·length ≤ n^3 (`forgetting_class_corpus`), and 3·length ≤ (k-1)(k²-2k+3) with k the number of future classes, S possibly infinite (`forgetting`). The original statement is rederived word for word as an `example`.
- `exists_forgetting_word_iff` had n^3. Now 3·length ≤ (n-1)(n²-2n+3) (`forgetting_word_corpus`).
- New: with postponable letters, every word containing each letter k-1 times forgets the beginning, if beginnings can be forgotten two at a time (`forgetting_blind`, from `blind`).

**4b. Brought back** (`one_list_behaviours`). The quotient used downstream removes finiteness from the first theorem. The set may be infinite; if its states behave in k ways, the bound of 3 holds with k for n, for every question whose acceptable answers agree on states of the same behaviour.

**No circle.** The proofs run `merge_later` → `one_list_later`; `merge_later`'s lemmas → `blind` → `forgetting_blind`; `separate_sharp` → `one_list_shorter` → `one_list_behaviours`; `merge_sharp` → `forgetting`. Two qualifications:
- 3 uses the counting lemma of 2, not the theorem `one_list_later`.
- 4b uses the quotient lemma written for 4a, not the forgetting theorem.

So this is a branching tree with proof paths of length three, not one line of four. `settles_of_complete` is the end of the old proof, copied out as a separate statement.

## Tried, with little or nothing

- **1:** the first bound, (n-m)+(m-1)^2, was correct but not attained for m ≥ 3. The search values (1, 3, 6 for m = 2, 3, 4) led to C(m,2).
- **2:** sampled postponable systems with n ≤ 5 reached (n-m)+C(m,2) for every m at n=4 and m ≤ 4 at n=5. This was random sampling, not exhaustive. With two permutations of five states the most found was 9; three operations are needed for 10. Commuting permutations reached only 5 (n=4) and 7 (n=5); I have no explanation or proof.
- **3:** for m=1 the bound still exceeds (n-1)^2 from n=4 (11 against 9). The counting cannot close this; it is the synchronising-word problem.
- **4a:** `ResetWords` (each letter keeps or resets the state) gains nothing: two different resets are not postponable. `OperationMonoids` has the opposite law, xyx = yx, and I did not pursue it. `ConstantHiddenParameter` is already sharp.
- **4b:** questions that separate states of the same behaviour are not covered; merging such states is a real cost.
- Not attempted: costs per operation, sets that can be left, composed systems.

The counting arguments in 2 and 3 resemble standard ones for homing and synchronising words of automata. I claim novelty only relative to this corpus.

## Next problem

Is C(n,2) needed for permutations at every size? (Proved for n=4; found by search for 3, 5, 6.)

    ∀ n ≥ 2, ∃ (E : Type) (read : E → Fin n → Bool) (eff : E → Fin n → Fin n),
      (∀ e, Function.Injective (eff e)) ∧
      Win (exact read eff) (ForGood eff (answers (reply Eq))) Set.univ ∧
      ∀ w, ListSettles read eff Set.univ (ForGood eff (answers (reply Eq))) w → n.choose 2 ≤ w.length

A six-state example: one operation does nothing but reads whether the state is 0; the others, 210345, 052134 and 043215, read nothing.

Files: `Main.lean`; searches `s.cpp`, `p.cpp`, `p3.cpp`.
