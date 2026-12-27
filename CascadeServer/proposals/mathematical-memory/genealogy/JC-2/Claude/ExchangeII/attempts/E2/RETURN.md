# Return

All in `Main.lean` (namespace `E2`), checked with leanv; no sorry or native_decide; axioms are only propext, Classical.choice, Quot.sound.

## Statement 1: proved, sharp
- `distinguish_le`: n worlds, k = number of answer values, any set of actions: a distinguishable pair is separated by at most n−k actions. Proof: agreement up to length m starts with ≥ k classes and gains one each round until stable.
- `sharp`: for every 2 ≤ k ≤ n, one action i ↦ min(i+1, n−1), answer i−(n−k) (truncated): worlds 0,1 need exactly n−k. (k=1: no pair is distinguishable.)

## Statement 2: proved
Call x,y *compatible* if they share an allowed answer.
- Static (`static_iff`): a coarsest sufficient record exists iff for every x, all worlds compatible with x have one common answer. The record is then "compatibility class". No finiteness of worlds or answers needed.
- With actions (`hasCoarsest_iff`): the same, with x~y meaning "for every sequence w, wx and wy share an answer" (answer may depend on w). The common answer need only be checked **now**, not after each w: x~y is action-stable, so checking every class covers the later ones. Again no finiteness.

So the shape does not change; the relation does. Read with one-step compatibility, the answer **does** change:
- static existence implies dynamic existence, for any actions (`static_imp_dynamic`);
- not conversely: 3 worlds, one action (`dynamic_not_imp_static`).

Extras:
- `coarsest_stable`: the dynamic coarsest record can be updated after an action without looking again.
- `dynamic_from_static`: if static coarsest s exists, the dynamic one is "s after every w", and |w| ≤ n−k suffices, k = number of s-values (uses statement 1).
- `long_words`: without it that bound fails: p+q worlds (p,q coprime), one action, a pair whose first incompatibility needs pq−1 actions.
- `infinite_example`: finiteness matters for the pairwise-union form ("two overlapping handled groups have a handled union"): H x = {a ≥ x} on ℕ passes it, yet has no coarsest record. The class form above is unaffected.

Records take values in the worlds' universe (enough: any record can be replaced by its quotient; this remark is not formalised).

## In the corpus (CascadeMemory/)
- Statement 2 static is essentially there: `Inquiry/Menus/CoarsestPartitions.lean`, `exists_coarsest_iff_offers_sharing` (arbitrary types, stated with setoids and answer → set of worlds); `SufficientPartitions.lean`, `exists_coarsest_iff` (finite, union-closed form). I re-proved rather than imported.
- Statement 1: `Dynamics/Bisimulation/RefinementRounds.lean` (`approx_card_eq_csr`, `setoid_chain_stationary`, `Deterministic.approx_iff_words`) gives stabilisation at about n−1 rounds; `Observation/Recovery/ConstantHiddenParameter.lean` gives ≤ n for a related setting. I found no n−k bound (grep search, not exhaustive).
- Dynamic version of statement 2: none found (same caveat).

## Recognition
1 is Moore's classical n−k bound for distinguishing states of a Moore machine. 2 static is routine; the dynamic form is the same argument on the largest stable subrelation.

## Exposure
Read only the view folder (and the leanv script). Seen unasked in my context: a memory index of note titles, a task list unrelated to this task, and tool/skill listings. I opened none and used none.
