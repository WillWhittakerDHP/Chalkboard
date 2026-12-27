# Where questions get back in, and what credit has to do with openness

Lean: `/tmp/claude-0/s/285422884652/scratchpad/lines/Y2/Main.lean`, compiled with `EXTRA` set to this folder (`Y2N2`, `Y2N3` are verbatim copies of N2 and N3). No `sorry`, new axiom or `native_decide`. "Argued" marks what is not in Lean.

## A. Attack

**Y0: situations are not essential; the act's freedom is.**
* `settling_iff`: on *any* meet-semilattice with a bottom, the settling conditions of non-retracting acts are exactly the lower sets containing the absurd and every complete commitment. No situations, negation or finiteness. On sets of situations this is Y0's theorem.
* The converse still builds the act from the given set `D`, as Y0 does.

**Y0 with N3's language: exactly the finite-answer questions survive.**
* `script_range`, for any set `W`: `D` is the settling condition of a script iff `D` consists of the subsets of the members of some finite non-empty `F` with `⋃F = W`.
* `script_iff_finite_answers`: these are the corpus's `mentionSome R` with a finite type of answers and one acceptable answer at least in each situation.
* `which_situation`: "which situation is it?" is an issue, so Y0's act exists, but for infinite `W` no script asks it.
* The direction from scripts to `F` stores nothing: `coarse_widen` shows that a script sees only finitely many distinctions between situations. The other direction puts the members of `F` in as guards.

**N3's guard is a yes/no question already: confirmed.** `guard_is_polar`: "if `p`, assert `a`" is settled at `c` iff `c ≤ p` or `c ⊓ p ≤ a`. With the stop deed this is "whether `p`" and nothing else. So N3's range theorem composes polar questions; it does not derive them. Openness as such needs no guard, only an act that is not an assertion (`quiet_iff_assertion`).

**N3's unreached commitments: essential, but two occasions suffice.**
* `one_occasion_closed`: what is done at the one commitment reached always agrees with some assertion, so it shows no openness.
* `assertible_iff`: over any family of occasions, with `y j` learned and `r j` left, one assertion reproduces everything iff `r j ≤ y j` and `y i ⊓ r j ≤ r i` for all `i, j`. Hence two recorded occasions can already show openness; the present one alone cannot.

**N1: single occupancy is not "one right answer", but it is "exactly one full answer".**
* `rivals_iff_bound`: with room for `n` occupants, rivals exist iff there is room left and there are more than `n` things to place. Some bound is essential to rivalry; the bound 1 is not.
* `one_answer`: with one occupant, settling commitments that overlap merge, so only partition questions arise. A three-situation script asks a question that is not of this kind.
* N1's `stop_rule_blind` still stands: nothing says which occupant is right. N1's transfer law is not redone for larger bounds.

**N2.**
* *Which determination matters* is supplied. `no_canonical_concern`: a determination that respects every renaming fixing what is held is constant on what is held. So what is held never singles out anything open.
* *Upward closure*: essential to N2's definition (`odd_turns_twice`), not to the idea. The *first* turn is unique for every condition (`first_turn_unique`) and agrees with N2's under closure (`firstTurn_iff_pivot`). N2's support theorem is not redone without closure.
* *The condition `F`* is not derived. In B it enters N3's act as a guard, "has it turned?", which is again polar.

## B. Attribution

**N2's turning bearer is not credit for the ground completed first.** The bearer is a premise; the credit goes to a ground. For grounds none of which contains another:
* the bearer belongs to every credited ground (`comp_mem`);
* the ground fixes the bearer iff it has one premise (`ground_fixes_bearer_iff`);
* the bearer fixes the ground iff it lies in only one ground (`bearer_fixes_ground_iff`).

So they coincide for all orders exactly when every ground is a single premise, N4's case.

**The law for joint grounds.** List grounds in order of completion. After withdrawing `T`, credit goes to the first ground `T` leaves whole (`credit_comp` ties this to the definition above). The verdict fails iff there is none (`credit_none`). Credit is asked after each withdrawal, more than N4 required.
* *Withdrawal only* (`verdict_law`): the least record is the family of minimal spoiling sets of at most `k` premises.
* *Withdrawal and credit*: keep the grounds credited after some withdrawal of at most `k` premises. They answer everything (`keep_answers`) and none can be dropped (`keep_least`).
* *Size* (`keep_length`): with grounds of at most `r` premises, at most `1 + r + ⋯ + r^k` are kept, however many there are. (From memory, unchecked: the skew set-pairs theorem should give `C(r+k, k)`.)
* *One-premise grounds* (`first_law`): the least record is exactly the first `k+1` in order.
* **Obstruction** (`order_partly_idle`): for joint grounds the order of the kept grounds is not always determined by the credits. `01, 02, 13` and `01, 13, 02` agree after every single withdrawal, though all three grounds are needed.

**Derived.** `barriers`: at every release the stop verdicts agree, and `first_law` at `k = 0` separates the orders, which gives `no_profile_attribution`. From `verdict_law`: `sameAtDepth` (the corpus's `sameAtDepth_iff`) and `surv_congr` (its `surv_sdiff_congr_iff`, where the joint grounds of an exclusion are the sets of admitted grounds ruling out every history with that reading). (`verdict_law` is proved much as the corpus does it.)

**Does openness have one form?** For a fixed act no; over all acts yes.
* `bear_run`: one non-retracting act that names no bearer, performed after each bearer is taken, leaves exactly N2's turning bearer. So an act does produce it.
* `order_needs_open`: for any act, if the order of learning changes the result, the act is open at the start. Hence N2-open implies this act is N3-open (`turn_open_act_open`).
* `act_open_turn_settled`: the converse fails. When only bearer 0 counts, order is idle and the act is still open. N3 varies *what* has been learned when one acts; N2 fixes that and varies only the order.
* `settled_iff_quiet_act`, the repaired conjecture: the turning bearer is independent of order iff *some* act settled at the start produces it. In the forward direction that act simply asserts the bearer; the content lies in the converse.
* Common theorem: `assertible_iff`. N3's settling is the instance where the occasions are the stronger commitments (`quiet_iff_two`). N2's is the instance where they are the orders (`turn_settled_iff`); there `y` is constant and the criterion shrinks to N2's fibre law. The unity is real but thin: *a determination is open when no assertion reproduces it over the occasions considered*. Which occasions count is supplied.

**When does the account without attribution suffice?**
* *Present verdicts and answers*: always.
* *Withdrawals of at most `k` premises* (`no_support_iff`): iff all ground systems that may be in force have the same minimal spoiling sets up to `k`.
* *The turning bearer, in every order* (`no_attribution_iff`): iff there is one bearer `i` such that every condition that may hold is just "`i` is present".
* N4's exclusion of the two sufficiencies fails for joint grounds (`exclusion_fails`): `{0}` and `{01, 02}` agree after every single withdrawal, and at the first the bearer is free of order.

## Still assumed
Contents combine and are ordered; acts do not retract; the family of occasions; the condition `F`; premises are distinguishable, finite, and arrive one at a time; which determination is of concern.

## What resisted
A canonical least record for joint grounds as an ordered list; only the set of kept grounds is canonical. A source of polar guards that is not itself a guard. Making an open act an *asking*.

## Next problem
The occasions carry the remaining weight. Given only a record of what was learned and done on several occasions, by one or more bearers, characterise the acts compatible with it, and decide when every such act is open at the present commitment. `assertible_iff` is the first case.
