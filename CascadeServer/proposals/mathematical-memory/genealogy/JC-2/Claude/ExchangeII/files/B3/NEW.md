# Three consequences

**1.** A system has n states (n ≥ 1). Finitely or infinitely many operations each show a reading and may change the state. A function f on states is given. Suppose that for every two states some finite sequence of operations either gives different readings on them, or gives equal readings and leaves two states whose f-values stay equal whatever is done afterwards. Then one fixed sequence of at most (n − 1)·n(n − 1)/2 operations does this for all pairs at once: after it, the readings alone determine the value of f now and after every further sequence.

**2.** An examination chooses each next test from the readings so far; tests may change what they examine. Afterwards the readings of some tests are lost, but which tests were performed is still known. The question is about the case as it was before testing. The remaining record determines the answer after the loss of the readings of any r tests if and only if, for every two cases with different answers, the examination performs different sequences of tests on them, or more than r distinct tests give different readings at the same step.

**3.** A finite set of cases and a question are given; several answers may be right in one case, and whatever settles a group settles its parts, the empty group included. Consider the smallest groups with no common right answer, and let N be their number. Choose tests one after another, each dividing as many of the remaining groups as possible, and at least one. If some k tests together always leave a group with a common right answer, then at most (1 + ln N)·k tests are chosen.

---

# Lean names and status

All proved in `New.lean`, with only `propext`, `Classical.choice`, `Quot.sound`; none rests on another Cascade theorem.

1. `B3.New.list_settles_what_lasts` (from `B3.exists_list_parted`). Families of n states that the operations do not leave. The sample has the bound n⁴. Not claimed to be sharp.
2. `B3.New.adaptive_survives_any_loss_iff` (from `B3.seen_iff`). Fixed batteries with any question: `B3.New.survives_any_loss_iff`.
3. `B3.New.greedy_for_any_question`. The formal statement asks for a finite list of the smallest groups; a finite set of cases has one.

**Searched in the corpus copy** by text only, not by statement shape. (1) `State/Observation/ForgettingWords.lean` has a cubic bound when states themselves must merge, without readings, and states the fourth power for the present case; no better bound was found. (2) Nothing found on losses from adaptive records; `Withdrawal/SurvivalDepth.lean` treats losses of at most h sources but asks a different question. For fixed tests this is the familiar minimum-distance condition of coding theory. (3) `Greedy` occurs only in `Choice/Transversal/Covers.lean`, for questions with one right answer. The covering bound itself is standard.
