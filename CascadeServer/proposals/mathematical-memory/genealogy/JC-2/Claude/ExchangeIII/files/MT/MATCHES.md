# Matches, written before any Lean was run

Written after reading Open, Durable, Device, Withdrawals, LocalSafety, ShortLists, Acts, ForgettingWords, part of Sharper and E1,
and the statement lines of the rest. Paper arguments were already in my head for all six; no proof had been written.

**P1. True.** 1. `E1` line 364 (set-valued answers, words up to `n.choose 2 - 1` decide). Missing: `A x a` as a set of answers,
`Trial.walk` (foldl) against `E1.run`, `Total`, and `choose 2 - 1 <= n^2/2`. 2. `Lists.exists_short` on two-element sets. 3. `ShortLists.short_pair`.

**P2. True.** 1. `Sharper.merge` (length `<= (n - image) * choose 2`, nothing left can still merge). Missing: `F = univ`, `image >= 1`,
corpus `after` against `Acts.after`, empty `S`. 2. `ShortLists.one_list_for_every_question` with no readings and "at most one state".
3. The corpus file `ForgettingWords` itself: only the cube, not half.

**P3. False as stated** (infinitely many deeds). 1. `AllLengths.infinite_fails` (record forgets which of two histories). Missing: a trivial group,
its actions, `G1.Linked`/`Keeps` form. Repair: `[Finite Y]`, `AllLengths.all_lengths`. 2. `Withdrawals.linked_iff`: only bounded lengths.

**P4. True.** 1. `LocalSafety.exists_settles` / `safe_iff`, `k = 2`, goal "`q` settled". Missing: candidates carried with the state
(`X := I x S`), `Forces` against `Win`, `cell` against `state`. 2. `Device.Forces.play`, `Forces.word`: a direct proof may be shorter.

**P5. False** (growth is `2^N`). 1. `LocalSafety`'s section on sharpness, for `only_down`, `only_local`; perhaps an example there with words as
situations. Own idea: a lock for each word of length `N`, a wrong act starts it again; a list must contain all `2^N` words, while
`log |locks|` is about `N`. Repair: `theta = 2` without the extra factor `N` of `exists_settles_log`; I expect this true by a weight argument.

**P6. True.** 1. Nothing on the shelf gives the lower bound; `Sharper.one_list_sharper` bounds from above, and `E1`'s attained
`choose 2 - 1` looks right but concerns one pair and set-valued answers. Own idea: `n` places in a row, neighbours exchanged, one look at place 0.
Helpful for the strategy: `Lists.exists_list` or `LocalSafety.exists_settles`, `ShortLists.win_of_listSettles`.
