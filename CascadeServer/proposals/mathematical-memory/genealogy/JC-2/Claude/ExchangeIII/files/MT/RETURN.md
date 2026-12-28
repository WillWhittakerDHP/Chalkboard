# Return: six paused problems

All six are closed in `Main.lean`; every theorem uses only `propext`, `Classical.choice`, `Quot.sound`.

| | outcome | theorem | what closed it |
|---|---|---|---|
| P1 | proved | `MT.p1` | shelf: `E1.dynCompat_of_choose` |
| P2 | proved | `MT.p2` | shelf: `Successor.merge` (Sharper) |
| P3 | refuted; true for finitely many deeds | `MT.not_p3`, `MT.p3_finite` | shelf: `VG.One.infinite_fails`, `VG.One.all_lengths` |
| P4 | proved | `MT.p4` | directly; only `Device`'s own lemmas; idea of `Acts.exists_settles` |
| P5 | refuted; true with `θ = 2` | `MT.not_p5`, `MT.p5_two` | own example and own weight argument; shelf lemmas as tools |
| P6 | proved | `MT.p6` | own example and count; shelf lemmas only for the existence of a strategy |

**P1.** Considered 3. The shelf gives `n.choose 2 - 1`, better than the `n²/2` asked. Missing: two definitions of running a word,
the relation read as a set of answers. False leads: none tried; `Lists.exists_short` and `short_pair` would have meant redoing the proof.
Judgement: seeing that "share an answer" is `E1`'s `Compat`.

**P2.** Considered 3. `merge` gives `(n - m) * n.choose 2` and a word after which nothing left can still merge; with the hypothesis,
everything has merged. False lead: the corpus file `ForgettingWords`, which has the same words but only the cube. Judgement:
"nothing more can merge" plus "every pair can" is "all merged"; the empty state set apart.

**P3.** Considered 3. `linked_iff` looks right but treats one bound at a time. The hidden assumption is that deeds are finitely many. The shelf's
counterexample has no symmetries; it was put into P3's form with a one-element group and the record that keeps nothing. Judgement: which
instance of the group, the record and the actions.

**P4.** Considered 3. `safe_iff` and `exists_settles` are P4 in other words (candidates carried along with the state, pairs, a goal that lasts).
I did not translate them: `Forces`, `cell` and `Win`, `state` differ enough that the direct proof (one pair after another, using
`Forces.play` and `Forces.word`) was shorter. Judgement: that choice.

**P5.** Considered 4. `exists_settles_log` has the bound `N 2^N log`; `need_finite_and_log` and `need_card` look like the lower bound, but they
concern one act being enough (`N = 1`), so say nothing about growth in `N`. Example: one lock for each word of `N` bits; a
wrong act starts it again. A list opening all locks contains all `2^N` words, so has at least `2^N - 1` acts, while the
logarithm of their number is about `N`. Repair: `12 * 2^N * log (|Γ| + 1)` acts are enough, with neither the shelf's extra factor `N` nor the
term `C N`. Each situation at distance `d` weighs `2^(N+1) - 2^(N+1-d)`; some act lowers the total weight by the number not yet
settled, so `2^(N+2)` acts halve that number. So base `2` is right (the locks leave a factor `N` open). Judgement: the example, and the weight.

**P6.** Considered 5. False leads: `E1`'s attained bound (one pair, sets of answers, one less), `Counter.exponential` (acts
not injective), `one_list_sharper` (from above only). Example: `n` places in a row, act `0` looks at place `0`, act `k + 1`
exchanges neighbours `k` and `k + 1`. All starts but one must be seen; the start at place `i` needs `i` exchanges and a
look of its own, and an exchange brings only one start nearer. Total `n.choose 2`. Used for the strategy: `Lists.exists_list`,
`win_of_listSettles`. Judgement: the example, and the cost `place + 1`.

**First guesses.** The guessed truth value was right for all six, and the first-ranked shelf result was the one used for P1, P2 and P3. For
P4 the first guess was right in content but not used. For P5 and P6 I guessed that the shelf would not suffice. `MATCHES.md` was written before
any Lean, but after the paper arguments; it is not evidence of matching without having solved.

**Limits.** No search was made outside the shelf, so nothing here is claimed new. The corpus was searched by text only, for P2 and P6;
`need_card` and `need_finite_and_log` were judged from statement lines, not read in full.

**Exposure.** See the structured return.
