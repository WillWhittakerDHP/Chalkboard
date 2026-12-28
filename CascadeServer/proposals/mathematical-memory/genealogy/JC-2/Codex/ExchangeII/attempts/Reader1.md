# Independent reading 1

I had no prior exposure in this session to these five problems or their solutions before opening Statements.md. I know standard finite automata techniques such as pair graphs and partition refinement. I consulted only /workspace/JC2/reciprocal/Statements.md (read twice), with the shell clock for timing. I did not use the optional files, outside sources, code experiments, or other readers' work. These are paper arguments.

I take a future sequence to be fixed, with its readings ignored. Words act in execution order, so that writing a set followed by a word denotes its image.

## 1. One list for every question

Write S for the closed starting set. First ignore readings. From S, whenever a pair of distinct current points can be merged by some word, append a shortest word merging that pair. Its length is at most C(n,2), since the unordered pairs before each step are distinct and off the diagonal (delete a loop if repeated). Each appended word drops image size, so at most n−1 are needed. On the resulting image every word is injective. This property persists on every subsequent image by composition.

Next refine the records. Call points equivalent if every word produces identical reading strings from them. Inequivalent points can be distinguished within n−1 steps. Indeed agreement on words of length at most j gives a sequence of refining partitions starting with one class at j=0. The next relation requires equal immediate readings and related successors for every operation, using the preceding relation on successors. Equality of consecutive partitions therefore gives permanent stability, and there can be at most n−1 strict refinements.

While two starts with identical records have inequivalent present points, append a word distinguishing those points. Each time the partition of starts by record strictly refines, so at most n−1 such words suffice. The total length is at most

    (n−1) C(n,2) + (n−1)² ≤ (n³−n)/2.

Let w be the complete list, I = S w, and B the set of present points for any possible record. All points of B are equivalent. Given a successful strategy for any particular question, run it afresh on starts in B, possible since B lies in S. It follows a single finite word u on all of B, by equivalence. Thus every continuation from B u has a common acceptable answer by the strategy guarantee and restriction to these starts.

Now u w sends I into I by closure and is injective there, hence acts as a permutation of finite order m. For any desired future v from B use the continuation w (u w)^(m−1) v from B u. Its image is precisely B v. This proves the universal guarantee.

## 2. An exponential example

Use states (i,b) for 0 ≤ i < k and b in {0,1}, plus two fixed points G and T. Start with G and every (i,0). Give G answer 1 and all others answer 0. All readings are constant.

For each i include an increment operation. At lower indices it sends ones to zeros and zeros to T. At i it sends zero to one and one to T. Higher indices are unchanged. A finish operation sends every bit state with value one to G and every zero to T.

Producing T permanently prevents agreement because G persists. Before finishing, a run avoiding T represents a binary integer with bit 0 least significant. The only safe increment selects the least zero and adds exactly one. Finishing is safe precisely at all ones. Agreement requires eliminating all bit states, so the first successful finish takes 2^k−1 increments and one finish. The resulting singleton G stays fixed.

## 3. Lost readings

For two runs with identical operation lists let D consist of the operation names occurring at positions with unequal readings. After erasing a set E of names the records coincide exactly when D is contained in E. Different lists always remain distinguishable. Thus a different-value pair with matching lists and |D| ≤ r witnesses failure by erasing D itself. Conversely any ambiguity supplies such a pair with D contained in the erased set, hence |D| ≤ r. Repeated occurrences count only once.

## 4. Noisy tests

Prove by induction on size that each subset A of S admits a fixed winning word. The empty set belongs to the family by downward closure from a successful terminal set (as usual each test admits a reading and the strategy terminates).

Follow the strategy from its root, choosing at each step a reading possible from every current point of A, updating the points by the test. Stop at a strategy leaf, a strict drop in size, or a test with no common reading. In the last case include that test in the word. This process terminates because any continuing common readings describe a feasible run from A for nonempty A.

At a leaf reached by common readings the full image of A belongs to the family, since it is contained in the strategy's terminal uncertainty set from S. All other readings along the same fixed word give subsets of that image, since transitions ignore readings. In either other stopping case every possible resulting set has size strictly below |A|. In particular, a reading of the test without a common reading excludes at least one point before taking the image.

There are only finitely many distinct resulting sets C, even for infinitely many readings. Process these sets in turn. If p is the suffix already appended, the full image C p lies in S and has size at most |C|. Append an inductively winning word for C p. Every actual branch from C at this stage has uncertainty contained in C p, and updates preserve inclusion. Downward closure therefore gives success for those branches. Success for previously handled sets persists by the family hypothesis. This completes induction and applies to S.

## 5. Gathering points

Mark each original pair as soon as its records differ or its current distance is at most ε. Marks persist by retention of records and nonexpansion. Pick an unmarked pair and apply a shortest witnessing word for its current points, available by hypothesis. It takes at most N² steps because no ordered pair before a step can repeat, by loop deletion. At least one new pair is marked. At most N² choices thus suffice, giving N⁴. This counts ordered pairs including the diagonal if the hypothesis includes it. With distinct pairs only and ε nonnegative, merged points already qualify.

If “two points” excludes the diagonal and ε may be negative, the claim under that alternative convention can fail. On three points with discrete distance take three constant maps, one per point, each reading whether its input equals its designated point. Every distinct pair can be distinguished, but the first map merges two indistinguishable inputs forever and distance zero exceeds negative ε. Under all-pairs quantification negative ε is impossible on a nonempty space.

## Timing

Shell clock UTC, 2026-12-27. Opened the statements at 23:23:42. Completed the first written pass at 23:24:45, about 63 seconds after opening. Timing and final review followed immediately.
