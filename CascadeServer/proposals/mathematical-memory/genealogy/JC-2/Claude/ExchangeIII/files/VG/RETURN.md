# Verification of G1, G2, G3

All three `Main.lean` compile here (8 to 10 s each): no sorry, no new axiom, no native_decide. I found no false Lean headline and no hypothesis that cannot hold. The faults are in what is already known, in what counts as a chain, and in problems left open that were within reach. My proofs are in `G1.lean`, `G2.lean`, `G3.lean` (standard axioms only). They import the authors' files, copied and compiled in `lib/`.

## G1

**Statements.** They match the words. `linked_fails` rules out unfair policies as well as fair ones, as claimed. `reach_iff` involves no withdrawals, though it stands under a heading about them.

**Known or light.**
- `supports_iff` is `Fair.record_iff` applied to pairs (history, withdrawal).
- `coarsest_iff` has the same form and proof as the corpus's `SufficientPartitions.exists_coarsest_iff_sSup`, with invariance added. `single_valued` is the fair version of `isCoarsestSufficient_ker`. Neither is cited.
- `blame_instance` holds for any question with one right answer that moves with the symmetries. It says nothing particular to error.

**Substance.** The linked part is the real content: `linked_fails`, `fair_and_linked`, `linked_iff`, `one_bit`. `linked_iff` and `one_bit` do use `supports_iff`.

**New (proved).** Their "next problem" is settled.
- `all_lengths`: with finitely many deeds, a policy for each number of withdrawals gives one policy for all. The converse holds too.
- `infinite_fails`: with infinitely many deeds this is false, already with two histories, one kind of withdrawal and no symmetries.

## G2

**Statements.** They match the words. I recomputed the six-state example: 15 operations, which is C(6,2).

**The chain**, read from the proof terms:
- `one_list_later` uses `merge_later`.
- `one_list_shorter` uses neither of them. It shares only `separate_sharp`, `near` and `settles_of_complete`. So nothing in 3 or 4, except `forgetting_blind`, rests on postponable operations.
- `blind` uses lemmas of `merge_later`, not the theorem. `merge_near` does not use `near`; the link is an analogy.
- `one_list_behaviours` uses `one_list_shorter`; it does not use `forgetting`.
- The return admits most of this. "Generation 1, 2, 3, 4" in the file overstates it: two roots, each with short branches.
- The outside client is real but thin: the corpus's own `after`, and two of its theorems with better numbers.

**Known (from memory, not looked up).** The merging bound, about n³/3, is the usual greedy one for synchronising words; (n³-n)/6 has been known since the 1980s (Frankl, Pin). C(n,2) is the classical length for homing sequences (Moore, Hibbard). The authors say "resemble"; that is too weak for these two. Combining them for every question at once, and for good, is what may be new. Nothing sharper is in the corpus.

**Is the bound attained?** I computed the shortest list that finishes both merging and telling apart, which is what the proof builds.
- n=3, at most two operations, readings of a restricted kind: equal to the bound for every m.
- n=4, 60,000 random systems: 9, 7, 5, 6 for m = 1, 2, 3, 4, against bounds 11, 8, 6, 6. Sampling only, so no proof that the bound can be lowered.

**New (proved).** `blind_sharper`: n-m occurrences are enough in place of n-1, and only of operations that merge something. `blind` is the case m=1. For permutations the empty list then serves, where `blind` asks n-1 of everything.

## G3

**Statements.** They match the words. "43 theorems" includes about a dozen helper lemmas. `outside`, `quiet`, `accusing_others`, `how_many` and `anybody` are close to unfolding definitions; `how_many` is a fact about the length of a list.

**Already in the corpus, and missed** (the author read only `Z1.lean`). `CascadeMemory/Support/Conflicts/StandingEntries.lean` treats the same object:
- `Stands` is `Verdict (Acc ..)` with the arrow reversed (`acc_is_stands`).
- `exists_stands_cycle_iff` is `ring_iff`; I derive the latter from it.
- `existsUnique_stands` is `wf_unique` for accusations. `wf_unique` is more general.

**Substance.** `price`, `truth_opens`, `every_order_iff` and `two_camps` survive restating without the definitions. As a graph statement, `every_order_iff` says: every order of one-pass deletion leaves a kernel iff each closed out-neighbourhood contains a loop-free set closed under arrows. I found it neither in the corpus nor in memory.

**Limit.** `price` is about adding words only. Taking words back is not covered, so "nobody can talk itself out of fault" should say "by saying more".

**New (proved).** Their "next problem" is true, in their own words: `again_reaches`. Without an odd ring, speaking again can reach a verdict from any state. The proof settles one mutually reachable group at a time and uses their `two_camps`. It gives the finite case of Richardson's theorem (`richardson`): no odd ring, then a verdict exists.

## Most valuable

`G3.two_camps` with `again_reaches`; then `G1.linked_fails` and `linked_iff` with `all_lengths`. In G2, `one_list_shorter`.

## Not done

I did not search Mathlib systematically, nor rerun the authors' own searches. I did not settle whether C(n,2) is needed at every n.

## Exposure

Read: the three folders, `Fair.lean`, parts of `growlib`, `leanv`, the corpus view. Start-up text showed titles of the owner's saved notes and a task list; neither was opened or used.
