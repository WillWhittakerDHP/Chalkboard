# Independent reading 2

I had no prior sight in this conversation of the five statements, their solutions or their Lean versions. I knew standard finite automaton ideas including minimum rank, pair graphs and binary counters. I cannot assess training-data overlap. I read only the supplied reciprocal/Statements.md (including rereads). I used the shell for reading it, timing and writing this note. I did not consult the optional files or any external source, run examples or check proofs in Lean. The following are paper proofs.

## 1. One list

Write S for the closed set, and Bw for the image of B under a word w, ignoring readings. Two distinct states can be merged by a word, if at all, in at most C(n,2) steps. Before each letter of a shortest merging word the unordered pair is distinct internally and never repeats along the path, since a loop could be deleted. The same bound holds for a shortest word giving different reading strings. Before each letter the two histories agree, the states cannot have coalesced, and a repeated unordered pair would again allow deletion.

Starting with S, whenever two distinct states of the current image can be merged, append a shortest merging word for them. Stop at an image U of size m. This costs at most n−m such words. Every word acts injectively on U. Now start a fresh partition of U with one block. Refine it by the reading strings produced from U by a growing suffix. Whenever two members of one block have current states that can give different future readings on a common word, append a shortest such word. Each addition increases the number of blocks, so at most m−1 additions suffice.

Let T be the concatenation, V=ST. Its length is at most (n−1)C(n,2) ≤ (n³−n)/2. Every word is injective on V by the property of U and the suffix. Each possible final information set B lies in V and all its members give identical readings on every common future word, by the stopping rule for the partition.

Fix a question settled by a strategy from S. Run this strategy afresh on B ⊆ S. It follows one branch w throughout B, so Bw lies in a successful terminal set. Success for good passes to subsets and to arbitrary word images by concatenation. Now wT sends V injectively into V by closure and hence permutes V. For some positive d its d-th power fixes V pointwise. Thus B = B(wT)^d is a word image of Bw and succeeds for good. This applies to every branch and question with the same T.

## 2. Exponential length

Use states (i,b) for 0 ≤ i < k and b a bit, and two fixed states G and P. Initially take G and every (i,0). Give answer 1 only at G and 0 elsewhere. Readings are constant. Since G persists, success requires the image to be {G}, which also suffices forever. Any appearance of P prevents success.

For each i include an increment letter. On positions j < i it sends bit 1 to 0 in place and bit 0 to P. At i it sends 0 to 1 in place and 1 to P. Higher positions are unchanged. Include one finish letter sending every 1 to G and every 0 to P.

Until a finish or poison, each position has one bit. The unique safe increment when any zero remains is at the least zero, increasing the represented integer by exactly one with position 0 least significant. At all ones no increment is safe. Finish is safe exactly there. Thus a shortest success takes 2^k−1 increments and one finish. The starting set is not closed.

## 3. Lost readings

For equal operation lists let D be the set of operation names occurring at indices where the two readings disagree. Erasing the readings for a set E of names makes the records equal exactly when D ⊆ E. Different lists remain distinct. If a pair with different q and equal lists has |D| ≤ r, erase D to contradict determination. Conversely the proposed condition excludes every collision between differing q values after any allowed erasure. Hence each possible surviving record has a unique q value. Repeated occurrences of a name count once.

## 4. Noisy tests

Choose a word T minimizing |ST|, and put U=ST. For any word w, UwT ⊆ U has at least |U| elements by minimality applied to TwT. Hence wT permutes U and some positive power fixes U pointwise. Such a power is a fixed list beginning with w. After this list every information set initially B ⊆ U ends as a subset of B for every possible record, since transitions ignore readings.

Consider any nonempty bad B ⊆ U outside the family. Follow the winning strategy from its root, keeping all of B possible. At each test, if a reading is possible for every current image of B, choose it and continue.

If a test has no common reading, end w with that test. Otherwise continue to the strategy leaf and take its word w. This process is finite since any infinite common path would be a possible infinite run from any member of B. With w now fixed, any record from B either loses at least one original member or retains all. The latter is impossible in the no-common-reading case. In the leaf case it yields exactly Bw, which is good by downward closure from the chosen leaf regardless of the actual readings. Append the remaining letters of the power. Good sets stay good by the hypothesis on updates, and lost members cannot be restored. Thus from B every resulting set is good or a proper subset of B.

Start with T and treat all nonempty bad subsets of U in decreasing order of size, appending the corresponding lists. Every list can only decrease a subset at its end, and goodness persists. After each size is treated no bad set of that size or larger remains, since a set of equal size can only stay identical or shrink. This yields the required list. For empty S the strategy already has the same empty information set at every step, with the usual convention concerning possible runs.

## 5. Gathering points

A pair already dealt with stays so under extension. A reading mismatch remains in the record and a sufficiently small distance cannot increase. For a current pair still needing attention choose a shortest successful word by the hypothesis on all points. Its ordered pairs just before successive maps are distinct, since deleting a segment between equal ordered pairs preserves the success of the suffix, with no earlier mismatch needed. Hence at most N² letters suffice. Start from the empty word and repeatedly pick an unresolved original pair and append such a word for its current images. At most N² picks are necessary, giving N⁴ letters overall. This also covers N=0, and the argument uses the same distance threshold convention throughout.

Shell UTC on 2026-12-27, from 23:23:47 through 23:24:51 including writing. No separate timings per statement.
