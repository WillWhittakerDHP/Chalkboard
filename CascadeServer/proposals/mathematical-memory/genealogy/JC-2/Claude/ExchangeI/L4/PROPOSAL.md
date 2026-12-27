# Distinction, then change; and where supposition enters

## Question
What is the least one must begin with for "question" and "settling a question" to be definable, and does the order in which the other ideas are added change what can be settled?

## Beginning
Two primitives on a type `S` of situations:

- **distinction**: one two-valued mark, `mark : S → Bool`;
- **change**: `act : A → S → S`.

One mark is enough, because changes bring other differences to it. With the mark alone there are at most two discernible situations. With change alone nothing can be told.

Derived:

| idea | definition |
|---|---|
| observation | a plan: stop, look at the mark and branch, or make a change |
| identity | `Same s t`: no word of changes ever makes the marks differ |
| question | a demand `Q : S → S → Prop`, the pairs that must be told apart |
| settling | no two live possibilities with one record remain in demand |
| reference | whether the demand is made of the *origin* of the run or of its *present* end |
| assertion | what holds throughout a record's cell (not developed) |
| existence | the set `P` of live possibilities |

Supposition ("had I done `w` instead") is not derivable from one run. It has to be added, and where it is added matters. Attribution and parts are not treated.

What each step permits: distinction permits demands. Change permits identity finer than the mark, and splits every question into origin and present. Supposition rejoins those two.

## Order theorem
Finite `S`, all proved in `Main.lean`:

1. **Present.** One run always settles which situation one is now in, up to `Same` (`present_settleable`). Hence all fair questions about the present are settled together (`present_all_fair`). *Fair* means never asking to separate the identical.
2. **Origin.** This can fail even when every single separation is settleable. In `Filters` (four situations) there are two changes, each repeatable, and they commute. "What would `a` show?" and "What would `b` show?" are each settleable, but not both (`would_settleable`, `would_both_unsettleable`).
3. **Two escapes.** The origin is recoverable if there is only one kind of change (`origin_of_single`), or if change never merges what identity separates (`origin_of_lossless`). In the second case every plan settles origin and present alike (`origin_iff_present`). So failure needs both *choice* and *loss*. Commuting and repeatability do not rescue it.
4. **Conjunction.** Joint settlement of settleable origin questions is free iff the single question "which origin?" is settleable (`conj_iff_which`).

## Rival orders
**Supposition before change.** Every word may be tried from one unspent origin.

- Its settleable questions are exactly the fair ones on finite `S` (`supposable_iff_fair`), and conjunction is unconditional.
- *What it expresses that a run cannot*: in `Filters`, both "would" questions jointly (`would_both_supposable`).
- *What runs express that it cannot*: no supposition world on the same situations, with any mark and any changes, has the settleable family of `Filters` (`runs_not_suppositions`).
- Conversely, on a finite carrier every supposition family is the run family of a world with one change (`suppositions_are_runs`). So the rival gains only when the world is held fixed. As a class of families it is strictly smaller.

**Identity before change.** Identify situations by the mark, then add change. Change descends to that quotient iff derived identity adds nothing (`identity_first_iff`). `Delay` (three situations) fails this. What this order gains is that one look settles every fair question; what it loses is any difference that shows only later.

## Maps
A map sends situations to situations and changes to changes, preserving the mark and commuting with change. Maps compose. A translated plan settles `Q` on the image iff the original settles the pullback of `Q` (`Map.settles_iff`).

## Operations
| operation | status |
|---|---|
| conjunction | union of demands; free for fair present questions (finite `S`); for origins, governed by item 4 |
| alternatives | not supported (below) |
| restriction | shrinking `P` preserves settlement (`SettlesOrigin.mono`) |
| sequence | `alike_seq`; origin answers persist (`SettlesOrigin.seq`); the full present answer persists (`which_seq`), but a weaker one can expire (`present_expires`) |
| iteration | finite repetition is repeated sequence; no unbounded iteration, and `Countdown` shows why finiteness is needed (`countdown_unsettled`) |

## What it cannot supply
A condition on sets of possibilities is a demand iff it is decided on pairs (`demand_iff_pairs`). "Name one of three situations that is not the case" is not, so it is no question here (`alternatives_not_demand`). Questions accepting any one of several overlapping answers need a further primitive.

## Computed, not proved
`search.py` enumerates worlds whose situations are pairwise non-identical, with distinct changes:

| worlds | total | origin not settleable |
|---|---|---|
| 3 situations, 2 changes | 1,476 | 0 |
| 3 situations, 3 changes | 14,820 | 0 |
| 4 situations, 2 changes | 292,896 | 41,472 |
| – commuting | 4,752 | 288 |
| – commuting and repeatable | 384 | 48 |
| – at least one change injective | 65,472 | 2,304 |

So no smaller failure than `Filters` occurs in the cases searched, and one lossy change beside one injective change already suffices.

## Known mathematics
Derived identity is Myhill–Nerode equivalence. Item 1 is Moore's homing experiment, and the origin failure is his observation that distinguishable states may admit no distinguishing experiment. Decision on pairs is the condition behind coherence spaces. I know of no source for the following, but did not search: the conjunction criterion, the comparison of whole families of settleable questions across the two orders, and `Filters` as a commuting, repeatable failure.

## Generate, resist, fail
- *Should generate*: testing that spends its object, persistence and expiry of answers, the value of a second copy.
- *Should resist*: overlapping answers, degrees of belief, and disagreement between inquirers.
- *Should fail when weakened*: without finiteness, item 1 fails (`Countdown`); without losslessness or singleness, origin recovery fails (`Filters`).

## Prediction
Let change be many-valued: `act a s` is a non-empty set. Call two situations separable if some plan gives them disjoint sets of possible records. I predict that item 1 fails: some world with at most four pairwise separable situations has no plan whose record always fixes the present situation. An exhaustive search finding none, or a proof of item 1 in that setting, refutes this.

## Next problem
Fix finite `S` and a set `T` of maps `S → S`. Characterise those `T` for which "which origin?" is settleable for *every* mark. One map, or all maps injective, suffices. Are there others with at least two maps, one of them non-injective, on four or more situations? Begin by classifying pairs of maps on four situations.
