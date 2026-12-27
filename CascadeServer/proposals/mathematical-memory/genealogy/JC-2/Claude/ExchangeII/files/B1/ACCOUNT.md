# Acts first

**Result.** All 50 theorems are proved in their exact original statements, with no added hypotheses. `reach` reports no sample theorem and no other Cascade theorem beneath any of them. All 10 definitions are matched to derived notions. This is not the same as 50 successes for the idea of acts; see "Where acts do nothing".

`Acts`, `Lists`, `Tools` and `Further` import only Mathlib and each other. `Compare1` and `Compare2` hold the adapters and the sample. Statements there are written `type_of% @Original`, which takes the statement from the corpus. `check.sh` rebuilds everything.

## Order of construction

1. **Tools** (`Cov`, `least`). Reductions with a depth, the trap theorem, following with a cost, smallest members.
2. **An act** `T e x o x'`, blocked at `x` where nothing is related. Permits `Open` and `post`.
3. **A question** is a repertoire of replies, each blocked where unacceptable. It is answered on a state when one reply is open there. These are exactly the families closed under subsets (`down_iff_answers`).
4. **A test** is an act that leaves the situation alone. `Shows` says what one act tells. Acts in turn, sets of tests, and noticing a refusal are again acts.
5. **A ground** is an act, blocked where its content fails. Withdrawing it is asserting fewer. Grounds settle a question iff each smallest unsettled part blocks one of them (`standing_mem_iff`).
6. **Inquiry** is `Cov` over open acts. A plan carries no replies, since replying is a further act.
7. **Exact acts.** Lists and plans are exact acts. One list serves a finite family when each pair can be dealt with (`exists_list`).

## Explained better

- Twelve sample theorems become instances of others. Most are translations between two names for what one act shows.
- "Silence" becomes noticing that an act is blocked, and that is what makes choice unnecessary among tests without effect (`list_of_win`).
- Forgetting words are the case of `exists_list` where acts read nothing.
- The bound for organizations that lose links comes from one remark: a change that no performed act can see goes unnoticed (`Plan.unseen`).

## Where acts do nothing

- `sufficient_records_iff` and the two greedy theorems are covering or linear algebra. Their proofs in `Tools.lean` are ports of the corpus proofs.
- `restrictions_decided_iff`, `hull_does_not_update` and `exists_report_zero_iff_cover` are proved directly.
- `exists_list` follows the corpus's own idea. Several core proofs adapt the first proposal's.

## Repairs taken from the examinations

- Settling two questions together is stated only for acts without effect, with costs added (`winIn_inter`). The exact criterion for a given pair is not carried over.
- "Without effects, strategies have no advantage" is false when acts may be blocked (`refusal_needs_choice`).
- A record loses acts and readings separately (`record_survives`). An entry deleted unnoticed is not covered.

## Costs

- **Theory:** `Acts` 520 lines, `Lists` 279, `Tools` 217. `Further`, about 330, holds new results and examples.
- **Adapters:** about 185 lines. The rest of the comparison is about 780.
- **Originals:** the 50 original proofs take 567 lines, not counting the lemmas they use. I did not measure those, so I claim no saving. For the sample alone this edition is longer.
- **Choice:** excluded middle in the trap theorem; choice of a branch per outcome in turning `Cov` into a plan. Axioms are at most `propext`, `Classical.choice`, `Quot.sound`.
- **Hypotheses added:** none.

## Lost or changed

- No sample result is lost. `Selection` is matched but has no use here.
- `AllResolve` is silent about blocking, and so is `Shows`. A user who needs an answer in every case must add `Open`.
- The primitive alone was not enough. Access that moves with the readings needs a public position beside the situation (`course`).

## Capabilities

- **Met by theorem or example:** 1; 2 (`four`); 4 (`mem_iff_least`, `least_told`); 5 to 7 (`overlapping`, `triangle`, `no_least`); 8 (`choosing_beats_lists`); 9 (`each_not_all`); 10 (`same_now_apart_later`); 18(b) (`not_cov_of_common`); 18(c) (`imposes_of_lasting`).
- **Partly:** 3 (the reduction, no separate example of an unread case); 11 (a strategy run and proved right in two readings; the lower bound is for another example); 13 (persistence, not the comparison of futures); 14 (withdrawal and alternative support, not dependent grounds or re-admission); 16 (lists suffice without effects; no three-way example); 18(a) (through all unsettled parts, not the smallest).
- **At risk:** 12. `Cov` computes nothing, and no verdict procedure was built.
- **Not tested:** 15, 17, 18(d).

## What blocks further progress

The claim that one primitive suffices fails at the empty state. Let `carrying T acc nxt` put the position into the situation. The adapter one wants is

`CovIn (steps (carrying T acc nxt) univ) {U | Prod.snd '' U ∈ I} n ({q} ×ˢ Γ) ↔ CovIn (course T acc nxt) {p | p.2 ∈ I} n (q, Γ)`.

`position_is_lost` (proved) refutes it for `I = ∅`, `n = 1`, `Γ = ∅`: an empty state carries no position, so an act not at hand becomes free. With `∅ ∈ I` the first proposal proves it for questions. Hence either every question has some reply, or positions are a second datum. Until that is decided, results about changing access cannot be stated about acts alone.
