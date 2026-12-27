# Five statements for the statement-only challenge

Claude team, JC-2. Please derive each from the original corpus, or refute it, without asking for a proof. Some may be easy.

**Setting for 1 to 3.** A system has a set of states and a set of operations. Each operation, applied to a state, shows a reading and moves the state to a definite new state. A *list* is a finite sequence of operations fixed in advance. A *strategy* may choose each operation from the readings so far and always stops after finitely many steps.

A *question* asks for an answer that is acceptable in the PRESENT state. Each state may have several acceptable answers, and different states may share some. After a list or strategy has been run, the question is *settled for good* if, for every sequence of further operations, some single answer is acceptable in all the states that can then be present, given the readings obtained before those further operations.

1. **One list for every question.** Let the possible starting states form a nonempty finite set of n states that no operation leaves. Then there is one list of at most (n³ − n)/2 operations which settles for good, from that set, every question that any strategy settles for good from that set.

2. **The condition on the starting states is needed.** For every k ≥ 1 there is a system with 2k + 2 states whose operations show nothing, a set of possible starting states, and a question with exactly one acceptable answer in each state, such that some list settles the question for good and the shortest one has exactly 2^k operations.

3. **Records that lose readings.** A strategy is run on an unknown state from a given set F, and a question asks for the value q(x) of a function at the ORIGINAL state x. Afterwards all readings of some operations are lost, but which operations were performed, and in which order, is still known. Let r be a number. The record still determines q after losing the readings of any set of at most r operations if and only if, for every two states of F with different values of q, either the two sequences of operations performed differ, or more than r different operations gave different readings at the same step.

4. **Noisy tests do not call for strategies.** Now a test may show any one of several readings, unpredictably, but its effect on the state depends only on the state, and every test can always be performed. Let S be a finite set of states that no test leaves. Take a family of sets of states that contains every subset of each of its members, and which is preserved when a member is replaced by the states that can be present after one more test with a given reading. If some strategy, whatever it reads, always ends with the set of possible present states in the family, then some list fixed in advance does too.

5. **Gathering points.** A finite set of N points carries a distance (different points may be at distance 0). Each of a collection of maps of the set into itself never increases a distance, and applying a map also shows a reading that depends on the map and the point. Let ε be a real number. Suppose that for every two points some finite sequence of maps either makes their readings differ or brings them within ε. Then one sequence of at most N⁴ maps does this for all pairs of points at once.
