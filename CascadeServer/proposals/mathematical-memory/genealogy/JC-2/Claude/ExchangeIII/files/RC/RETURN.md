# RC: when is no operation ever regrettable?

I kept Q1 and answered Q1-Q5 and most of Q6. Everything marked *proved* is in `Main.lean`: no sorry, no new axiom, no native_decide. Axioms are at most propext, Classical.choice, Quot.sound.

A *situation* is a set of candidates with the position each would now be in. A *goal* is any set of situations that extra knowledge cannot spoil: learning a fact, reaching a place, or both.

## Strongest result (proved)

**Main theorem** (`nothing_lost_tfae`). These are equivalent:
1. every goal forceable before an operation is still forceable after it, from every situation;
2. the same after any whole play;
3. (a) no operation takes two states with the same reading to one state, and (b) each move of each single known state can be undone.

So safety against goals not yet known is read from the table on single states and pairs. The hard part is `return_theorem`: (b) gives a different way back for each state, yet under (a) one adaptive strategy brings all remaining candidates back at once, without knowing the true one.

**Measurement without trace** (`learn_all_and_return`). In such a device one strategy learns everything any experiment could tell and ends where it began.

## Knowledge alone (proved)

- `no_question_lost_iff`: no operation destroys an answerable question iff (a) holds up to indistinguishability. Undoing is not needed.
- `knowledge_pairwise`: for a particular candidate set, permanent answerability is decided by its pairs.
- `identify_fast`: then (|C|-1)(|S|-1) operations suffice to learn everything about C.
- `shy_pairs`, `shy_not`: without the condition this fails. In a 3-state device every pair can be told apart, but no strategy identifies the state.

## Where small tests fail (proved)

- `control_no_finite_arity`: for every k there is a set of k+1 candidates from which some play cannot be undone, though every play from every proper subset can. So for one candidate set no fixed size of test suffices.
- `free_pairwise`: in any device, if each pair in C can be separated at no cost *starting from C*, then C is identified at no cost.
- `free_no_finite_arity`: "starting from C" is essential. For every k ≥ 2 some k candidates are identifiable, not freely, while every proper subset is freely identifiable.

## Costs (proved)

- `wheels_long`: undoing can be long. With blind wheels of pairwise coprime sizes n_i, each known state returns in n_i - 1 steps, but undoing one step for all wheels together takes at least ∏ n_i - 1. (Argued: with prime sizes this is superpolynomial in |S|.) (a) and (b) hold there.
- `undo_fast`: if (a), (b) hold and every two states can be told apart, undoing any play from C takes at most |C|(|S|-1). Only what cannot be known makes undoing expensive.

## What failed or is limited

- I first hoped the main theorem would localise: a candidate set is safe if its pairs are. False: `control_no_finite_arity`.
- For devices that do have regrettable operations I have only the pairwise knowledge test and `free_pairwise`, and no efficient test for control safety of one set.
- (a) and (b) cover all goals. If only some are possible, they are sufficient, not necessary.
- Argued, not proved in Lean: the bound for C = S improves to |S|(|S|-1)/2 by Moore's counting; and if indistinguishability classes have at most c states, undoing costs at most about |S|² + |S|^c.
- Novelty is unchecked. `short_word` is Moore's classical bound.

## Next problem (stated in Lean, unproved)

If a candidate set is unsafe, does a play of polynomial length already show it?

```lean
def ShortLossWitness : Prop := ∃ c : ℕ, ∀ (n : ℕ) (A O : Type)
  (D : Device (Fin n) A O) (B : Finset (Fin n)), ¬ SafeSet D B →
  ∃ u : List A, u.length ≤ (n + 1) ^ c ∧ ∃ x ∈ B,
    ¬ Forces D (Returned id) (cell D B id u x) (run D u)
```

I expect it to be false: combine the coprime wheels with a loss that occurs only at one joint position. For knowledge the analogous statement is true, since pairs decide it (argued).

## Exposure

Only Mathlib was used. A user-memory index (titles only) and server descriptions were in my context; I opened and used none.
