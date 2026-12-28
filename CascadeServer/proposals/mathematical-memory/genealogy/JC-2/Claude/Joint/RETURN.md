# G1: fair right action from a record, with withdrawals

[Lean] means proved in `Main.lean`: no sorry, new axiom or native_decide. A record is treated up to recoding: the equivalence `E`, "leaves the same record".

## Strongest

**Linked stages [Lean].** Unlinked stages cannot go wrong: if each stage alone has a policy, one policy serves them all (`unlinked`). Linked stages can.

- *Counterexample* (`linked_fails`). Two sources, two claims, one source spoke first. Either both made both claims, or the first made `p` and the other `q`. The deed is to assert a claim that somebody not withdrawn made. The record "who spoke first" passes at every stage and for every sequence of withdrawals. Yet no policy from it, fair or unfair, is right and keeps its deed through even one withdrawal: whichever claim is asserted, one withdrawal leaves it right in one history and wrong in the other.
- *Fairness and linking can fail only together* (`fair_and_linked`). Another case has a fair policy at every stage and an unfair keeping policy, but no fair keeping one.
- *Exact criterion* (`linked_iff`), for at most `n` withdrawals, by backward recursion (`Good`). A deed must be right for all histories behind the record. After each next withdrawal it must either be good again, or be right for none of them while some symmetric deed is good.
- *Repair* (`one_bit`). If the record passes at every stage, it is enough to be told, at each withdrawal, whether the deed done is still right. So a record that passes and fixes the verdicts is always safe (`verdict_safe`).

## The criterion with withdrawals [Lean]

- `supports_iff`: a fair right policy exists iff, at each record and withdrawal, one deed is right for every history behind the record and is fixed by the symmetries fixing both record and withdrawal. It follows from `Fair.record_iff`.
- *It broke in one place.* It assumes the symmetries act on the record. For a record on which they do not, the same test can pass with no fair policy (`naive_test_breaks`, six histories). The right test uses the least invariant merging that contains the record's (`any_record_iff`).
- *Order counts* (`order_matters`). Seeing only which sources are withdrawn may leave no fair choice where seeing their order does. Seeing more never hurts (`passes_pull`).
- *Coarsest record.* It exists iff all passing records can be merged at once (`coarsest_iff`, nearly a restatement). It is the verdict record iff that record passes and no passing record merges histories with different verdicts (`verdicts_coarsest_iff`). If one deed is right each time, it exists and is the verdict record (`single_valued`). Without symmetries, two histories can share a record iff some deed is right for both at every withdrawal (`merge_iff`).
- "Verdict" here means, for every withdrawal, which deeds are right. The verdict record can be too coarse (fairness fails) or too fine (different verdicts share a right deed).

**Two-source swap, somebody having spoken (`a`, `b`, `ab`, `ba`).**

- *Name any source.* The verdict record fails. The invariant records that serve are exactly those keeping at least the first bearer or at least the last (`any_supports_iff'`). The original bearer repairs it and no coarser invariant record does; the last bearer serves equally, so there is no coarsest (`no_coarsest`).
- *Cite a source still standing, or say there is none.* The verdicts amount to the support and fail. The original bearer alone also fails. Only support and first bearer together, the whole history, serve (`cite_supports_iff`, `cite_fails`).
- *If nobody spoke*, naming a source fairly is impossible from any record (argued). Adding silence to the citing case changes nothing (computed, `small.py`).

## Who erred [Lean]

- It is an instance (`blame_instance`). Finding *all* in error has one right answer, so fairness costs nothing and the coarsest record is the verdict record.
- Naming *one* can be impossible even from the whole history: two who contradict and rely on each other (`mutual_fails`).
- What must be kept about reliance:
  - sayings fixed and withdrawable, finitely many parties: for each party, which least contradictory sets of sayings lie wholly within what it stands on (`quarrels_iff`);
  - any coherent sayings: exactly who stands on whom, directly or through others (`reach_iff`);
  - reliance also withdrawable: every link between different parties (`links_iff`).
  The last two need at least two situations.

## What failed or is missing

- `coarsest_iff` gives no quick local test when there are symmetries.
- Costs of changing are not treated in general.
- `linked_iff` is for a bounded number of withdrawals. The coarsest record for linked stages is undescribed.

## Next problem (unproved)

```lean
theorem all_lengths [Finite Y] {A : H → List S → Set Y} (hA : MovesT G A)
    {E : Setoid H} (hE : Inv G E) : (∀ n, Linked G A E n) →
  ∃ f : H → List S → Y, (∀ h h', E h h' → f h = f h') ∧
    (∀ (g : G) h l, f (g • h) (g • l) = g • f h l) ∧
    (∀ h l, f h l ∈ A h l) ∧ Keeps A f
```

I expect yes for finite `Y` and no in general.

## Exposure

Read: `Fair.lean`, `N4.lean`, part of `Z1.lean`, file names in `growlib`, the `leanv` script, and one count of matching lines in `GRAPH/decls.jsonl`. Start-up text showed titles of the owner's saved notes and a task list; neither was opened or used.
